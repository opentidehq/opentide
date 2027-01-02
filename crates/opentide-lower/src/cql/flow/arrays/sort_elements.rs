//! The subquery that `array:sort()` reads its elements in order with. [`lemma_sorted_input`]
//! is the row that holds the list, [`lemma_elements_table`]
//! is its table before the aggregate: one row for each element, in the place that it has.
//! [`lemma_sorted_list`] is what the aggregate reads of such a table: one item for each row,
//! none after a later one. [`lemma_text_order`] is how the order of the plan stands to that
//! of the page, for texts. [`lemma_sorted_group`] is the one row of the `group` that holds
//! that aggregate, and [`lemma_scalar_row`] what a scalar subquery of one row is worth.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::split_nodes::lemma_cell;
#[cfg(verus_keep_ghost)]
use crate::cql::flow::sort_terms::folded as lower_folded;
#[cfg(verus_keep_ghost)]
use crate::cql::stages::Asked;
#[cfg(verus_keep_ghost)]
use crate::cql::stages::rows::{ReadAs, arranged, folded, stand};
#[cfg(verus_keep_ghost)]
use crate::told::expanded::{
    Opening, cell, elements, lemma_count, lemma_expand_tells, lemma_row_is, lists_of, rows_of,
    spread,
};
#[cfg(verus_keep_ghost)]
use crate::told::folded::{every, group_at, group_own, lemma_one_row, row_said};
#[cfg(verus_keep_ghost)]
use crate::told::groups::ended::{
    are_sorted, item_of, item_order, lemma_items_placed, lemma_items_sorted, orders_by,
};
#[cfg(verus_keep_ghost)]
use crate::told::rows::within;
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_map_tells, set_on};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_is_order};
#[cfg(verus_keep_ghost)]
use crate::words::{DropKeep, Maps};
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{Item, values_in_turn, when_empty};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Site, Stop, Table, Tuple, is_order, picked, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{as_map, each, each_row};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::present;
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept_columns::lemma_over;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{By, as_keys, places};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, sets, table, term, terms, written};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::staying;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, holds, key, one, own, value_at};
use vstd::prelude::*;

verus! {

/// One constant gives one value.
#[verifier::spinoff_prover]
proof fn lemma_one_term(w: World, of: Seq<means::Term>, at: Scope)
    requires
        of.len() == 1 && of[0] is Const,
    ensures
        terms(w, of, at) matches Ok(values) && values.len() == 1,
{
    reveal(terms);
    reveal(term);
    reveal_with_fuel(each, 2);
}

/// One row of one constant, written, is one row.
#[verifier::spinoff_prover]
proof fn lemma_written_constant(
    w: World,
    columns: Seq<Text>,
    rows: Seq<Seq<means::Term>>,
    at: Scope,
)
    requires
        rows.len() == 1 && rows[0].len() == 1 && rows[0][0] is Const,
    ensures
        written(w, columns, rows, at) matches Ok(got) && got.len() == 1,
{
    let row_at = at.part(0);
    assert(terms(w, rows[0], row_at) matches Ok(values) && values.len() == 1) by {
        lemma_one_term(w, rows[0], row_at);
    }
    reveal(written);
    reveal_with_fuel(each_row, 2);
}

/// A `values` of one row of one constant gives one row.
#[verifier::spinoff_prover]
proof fn lemma_one_constant(w: World, p: means::Plan, at: Scope)
    requires
        p matches means::Plan::Values { columns, rows } && rows.len() == 1 && rows[0].len() == 1
            && rows[0][0] is Const,
    ensures
        table(w, p, at) matches Ok(got) && got.len() == 1,
{
    if let means::Plan::Values { columns, rows } = p {
        lemma_written_constant(w, columns, rows, at.part(9));
        assert(table(w, p, at) == written(w, columns, rows, at.part(9))) by {
            reveal(table);
        }
    }
}

/// The `map` that reads the list that the subquery is passed, over one row of a constant,
/// gives one row with the list in its column.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_sorted_input(
    w: World,
    p: means::Plan,
    at: Scope,
    each: Text,
    list: Text,
    v: Value,
)
    requires
        p matches means::Plan::Map { input, set, keep, drop } && {
            &&& keep is None && drop.names.len() == 0 && drop.like.len() == 0
            &&& set.len() == 1 && set[0].0 == each && set[0].1 == means::Term::Param(list)
            &&& *input matches means::Plan::Values { columns, rows } && columns.len() == 1
                && rows.len() == 1 && rows[0].len() == 1 && rows[0][0] is Const
        },
        at.params.contains_key(list) && at.params[list] == v,
        own(each) && forall|i: int| 0 <= i < each.len() ==> each[i] != '.',
    ensures
        table(w, p, at) matches Ok(got) && got.len() == 1 && cell(got[0], each) == v,
{
    if let means::Plan::Map { input, set, keep, drop } = p {
        let values: spec_fn(Record) -> Seq<Value> = |row: Record| seq![v];
        assert forall|here: Scope, k: int|
            within(here, at) && 0 <= k < set.len() implies #[trigger] gives(
            w,
            set[k].1,
            here,
            values(here.row)[k],
        ) by {
            reveal(gives);
            assert forall|there: Scope| #[trigger] alike(there, here) implies (term(
                w,
                set[k].1,
                there,
            ) matches Ok(u) && u == values(here.row)[k]) by {
                reveal(term);
                assert(there.params == at.params);
            }
        }
        lemma_map_tells(w, p, at, values);
        if let means::Plan::Values { columns, rows } = *input {
            let below = at.part(0);
            lemma_one_constant(w, *input, below);
            let base = table(w, *input, below)->Ok_0;
            let row = set_on(base[0].row, set, keep, drop, seq![v]);
            let written = Seq::new(set.len(), |k: int| (set[k].0, seq![v][k]));
            assert(written =~= seq![(each, v)]);
            lemma_over(staying(base[0].row, keep, drop), written, each);
            assert(written.drop_last() =~= Seq::<(Text, Value)>::empty());
            assert(value_at(row, each) == v) by {
                reveal_with_fuel(opentide_semantics::value::place, 2);
                assert(written.last() == (each, v));
            }
            lemma_cell(row, each);
        }
    }
}

/// An `expand` of a column of one row that holds a list, in place, gives a row for each
/// element, in order, with the element in the column. A value that is no list is one
/// element, and `missing` none.
pub(in crate::cql) proof fn lemma_elements_table(
    w: World,
    p: means::Plan,
    at: Scope,
    t: Tuple,
    each: Text,
    items: Seq<Value>,
    v: Value,
)
    requires
        p matches means::Plan::Expand { input, columns, index, missing, empty, maps } && columns
            == seq![(each, each)] && index is None && taken(w.env, missing) is Drop && taken(
            w.env,
            empty,
        ) is Drop && table(w, *input, at.part(0)) == Ok::<Table, Stop>(seq![t]),
        cell(t, each) == v,
        forall|maps: Maps| #[trigger] elements(v, maps) == items,
    ensures
        table(w, p, at) matches Ok(rows) && rows.len() == items.len() && forall|i: int|
            0 <= i < items.len() ==> value_at((#[trigger] rows[i]).row, each) == one(items[i]),
{
    if let means::Plan::Expand { input, columns, index, missing, empty, maps } = p {
        let o = Opening {
            columns,
            index,
            missing: taken(w.env, missing),
            empty: taken(w.env, empty),
            maps: taken(w.env, maps),
            most: None,
        };
        lemma_expand_tells(w, p, at, seq![t]);
        let all = seq![t].map_values(|t: Tuple| rows_of(t, o));
        assert(all =~= seq![rows_of(t, o)]);
        assert(spread(seq![t], o) =~= rows_of(t, o)) by {
            seq![rows_of(t, o)].lemma_flatten_one_element();
        }
        let lists = lists_of(t, o);
        assert(lists.len() == 1);
        assert(lists[0] == elements(v, o.maps));
        assert(opentide_semantics::nodes::longest(lists) == items.len()) by {
            reveal_with_fuel(opentide_semantics::nodes::longest, 3);
        }
        lemma_count(t, o);
        assert forall|i: int| 0 <= i < items.len() implies value_at(
            (#[trigger] rows_of(t, o)[i]).row,
            each,
        ) == one(items[i]) by {
            lemma_row_is(t, o, i);
            assert(o.columns[0].1 == each);
        }
    }
}

/// One item for each of `n` rows: no row has two.
pub(in crate::cql) open spec fn each_once(out: Seq<Item>, n: nat) -> bool {
    &&& out.len() == n
    &&& forall|i: int, j: int| 0 <= i < j < n ==> (#[trigger] out[i]).row != (#[trigger] out[j]).row
}

/// The values of items that are sorted by [`text_key`] are the elements in an order that
/// `array:sort()` of texts allows.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_text_arranged(
    q: Asked,
    order: Seq<By>,
    descending: bool,
    items: Seq<Value>,
    rows: Table,
    each: Text,
    value: spec_fn(Record) -> Value,
    by: spec_fn(Record) -> Seq<Value>,
    out: Seq<Item>,
)
    requires
        order.len() == 1,
        order[0].missing is Last,
        order[0].dir is Desc <==> descending,
        rows.len() == items.len(),
        forall|i: int|
            0 <= i < items.len() ==> value_at((#[trigger] rows[i]).row, each) == one(items[i]),
        forall|i: int| 0 <= i < items.len() ==> one(#[trigger] items[i]) == items[i],
        forall|row: Record| #[trigger] value(row) == value_at(row, each),
        forall|row: Record| #[trigger] by(row) == seq![text_key(q, one(value_at(row, each)))],
        are_sorted(order, rows, every(rows.len()), value, by, out),
        each_once(out, items.len()),
    ensures
        ({
            let turn = out.map_values(|i: Item| i.row);
            let sorted = Seq::new(items.len(), |i: int| items[turn[i]]);
            &&& is_order(turn, items.len())
            &&& out.map_values(|i: Item| i.value) == sorted
            &&& arranged(q, sorted, false, descending)
        }),
{
    hide(places);
    hide(stand);
    let turn = out.map_values(|i: Item| i.row);
    let sorted = Seq::new(items.len(), |i: int| items[turn[i]]);
    let n = items.len();
    assert forall|k: int| 0 <= k < n implies {
        let r = (#[trigger] out[k]).row;
        &&& 0 <= r < n
        &&& out[k].value == items[r]
        &&& out[k].place == as_keys(seq![text_key(q, items[r])])
    } by {
        assert(out[k] == item_of(rows, value, by, out[k].row));
        let r = out[k].row;
        assert(every(rows.len()).contains(r));
        assert(value(rows[r].row) == value_at(rows[r].row, each));
        assert(by(rows[r].row) == seq![text_key(q, one(value_at(rows[r].row, each)))]);
        assert(one(items[r]) == items[r]);
    }
    assert(out.map_values(|i: Item| i.value) =~= sorted);
    assert forall|i: int, j: int| 0 <= i < j < sorted.len() implies !(stand(
        q,
        ReadAs::Text,
        !descending,
        false,
        false,
        #[trigger] sorted[i],
        #[trigger] sorted[j],
    ) is After) by {
        lemma_text_order(q, order, descending, sorted[i], sorted[j]);
        assert(!(places(order, out[i].place, out[j].place, order.len()) is After));
    }
}

/// What a text sort orders an element by: its letters without case, and no value for none.
pub(in crate::cql) open spec fn text_key(q: Asked, x: Value) -> Value {
    if x is Missing {
        Value::Missing
    } else {
        Value::Str(folded(q, x))
    }
}

/// For a text, [`text_key`] is what `lower` gives in the case of a sort, as
/// [`crate::cql::flow::sort_terms::lemma_lower_worth`] says of the plan's key.
pub(in crate::cql) proof fn lemma_text_key_is_lower(q: Asked, v: Value)
    requires
        v is Str || v is Missing,
    ensures
        lower_folded(q.env, "cql:sort_case"@, v) == text_key(q, v),
{
}

/// By one key that is [`text_key`], with rows without a value last, two elements stand as
/// they do in a sort of texts ([`stand`]).
pub(in crate::cql) proof fn lemma_text_order(
    q: Asked,
    order: Seq<By>,
    descending: bool,
    x: Value,
    y: Value,
)
    requires
        order.len() == 1,
        order[0].missing is Last,
        order[0].dir is Desc <==> descending,
    ensures
        places(order, as_keys(seq![text_key(q, x)]), as_keys(seq![text_key(q, y)]), 1) == stand(
            q,
            ReadAs::Text,
            !descending,
            false,
            false,
            x,
            y,
        ),
{
    let a = as_keys(seq![text_key(q, x)]);
    let b = as_keys(seq![text_key(q, y)]);
    assert(a[0] == key(text_key(q, x)) && b[0] == key(text_key(q, y)));
    reveal_with_fuel(places, 2);
}

/// An aggregate that lists one value of each row in an order, over rows that are each read
/// once: the values of a sequence that has one item for each row, none after a later one.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_sorted_list(
    w: World,
    a: means::Aggregate,
    table: Table,
    members: Seq<int>,
    turn: Site,
    here: Scope,
    value: spec_fn(Record) -> Value,
    by: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        a.agg is List,
        !a.each,
        a.of matches Some(x) && forall|there: Scope|
            #![trigger within(there, here)]
            within(there, here) && good(there.row) ==> gives(w, x, there, value(there.row)),
        a.order matches Some(means::Choice::Set(keys)) && orders_by(w, keys, here, by, good),
        members.no_duplicates(),
        forall|k: int| 0 <= k < members.len() ==> good(table[#[trigger] members[k]].row),
    ensures
        a.order matches Some(means::Choice::Set(keys)) && exists|out| #[trigger]
            each_once(out, members.len()) && are_sorted(
                opentide_semantics::meaning::by(w, keys),
                table,
                members,
                value,
                by,
                out,
            ) && values_in_turn(
                w.env,
                opentide_semantics::meaning::agg(w, a),
                table,
                members,
                turn,
                here,
            ) == Ok::<Seq<Value>, Stop>(out.map_values(|i: Item| i.value)),
{
    reveal(opentide_semantics::meaning::agg);
    reveal(opentide_semantics::meaning::ordering);
    let made = opentide_semantics::meaning::agg(w, a);
    let keys = a.order->Some_0->Set_0;
    let order = opentide_semantics::meaning::by(w, keys);
    assert(made.order == Some(order));
    lemma_items_placed(w, a, table, members, here, value, by, good);
    let of = |i: int| item_of(table, value, by, i);
    let items = members.map_values(of);
    let places = picked(w.env, here.site, items.len());
    assert(is_order(places, members.len())) by {
        assert(is_order(Seq::new(items.len(), |i: int| i), items.len()));
    }
    let read = places.map_values(|i: int| members[i]);
    assert(read.map_values(of) =~= places.map_values(|i: int| items[i]));
    lemma_is_order(places, members.len());
    assert(read.no_duplicates()) by {
        assert forall|i: int, j: int|
            0 <= i < read.len() && 0 <= j < read.len() && i != j implies read[i] != read[j] by {
            assert(places[i] != places[j]);
            assert(places.contains(places[i]) && places.contains(places[j]));
        }
    }
    assert forall|x: int| #[trigger] read.contains(x) <==> members.contains(x) by {
        if read.contains(x) {
            let k = choose|k: int| 0 <= k < read.len() && read[k] == x;
            assert(places.contains(places[k]));
            assert(members.contains(members[places[k]]));
        }
        if members.contains(x) {
            let j = choose|j: int| 0 <= j < members.len() && members[j] == x;
            assert(places.contains(j));
            let k = choose|k: int| 0 <= k < places.len() && places[k] == j;
            assert(read[k] == x);
        }
    }
    lemma_items_sorted(order, table, members, read, value, by);
    let out = opentide_semantics::function::sorted(read.map_values(of), item_order(order));
    assert(each_once(out, members.len()));
    assert(are_sorted(order, table, members, value, by, out));
}

/// What such an aggregate says of the values that it reads: the list of those that are not
/// missing, and where there is none what the node says of an empty one.
pub(in crate::cql) open spec fn listed_said(a: means::Aggregate, values: Seq<Value>) -> Value {
    let read = present(values);
    if read.len() == 0 {
        when_empty(a)
    } else {
        Value::List(read)
    }
}

/// A `group` without keys whose one aggregate lists a value of each row in an order, and
/// which gives its row also where it reads none: one row, whose column lists the values of
/// a sequence that has one item for each row read, none after a later one.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_sorted_group(
    w: World,
    p: means::Plan,
    at: Scope,
    rows: Table,
    value: spec_fn(Record) -> Value,
    by: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        p matches means::Plan::Group { input, names, keys, aggs, max_groups, on_empty, .. } && {
            &&& names.len() == 0
            &&& keys.terms.len() == 0
            &&& max_groups is None
            &&& on_empty matches Some(c) && taken(w.env, c) is Row
            &&& table(w, *input, at.part(0)) == Ok::<Table, Stop>(rows)
            &&& aggs.len() == 1
            &&& aggs[0].agg is List && !aggs[0].each && aggs[0].condition is None
            &&& aggs[0].max is None && aggs[0].estimate is None
            &&& aggs[0].of matches Some(x) && forall|there: Scope|
                #![trigger gives(w, x, there, value(there.row))]
                good(there.row) ==> gives(w, x, there, value(there.row))
            &&& aggs[0].order matches Some(means::Choice::Set(order)) && forall|here: Scope|
             #[trigger]
                orders_by(w, order, here, by, good)
        },
        forall|k: int| 0 <= k < rows.len() ==> good(#[trigger] rows[k].row),
    ensures
        p matches means::Plan::Group { aggs, .. } && aggs[0].order matches Some(
            means::Choice::Set(order),
        ) && (exists|out| #[trigger]
            are_sorted(
                opentide_semantics::meaning::by(w, order),
                rows,
                every(rows.len()),
                value,
                by,
                out,
            ) && each_once(out, rows.len()) && (table(w, p, at) matches Ok(got) && got.len() == 1
                && got[0].row == row_said(
                aggs,
                seq![
                    listed_said(
                        opentide_semantics::meaning::agg(w, aggs[0]).agg,
                        out.map_values(|i: Item| i.value),
                    ),
                ],
            ))),
{
    hide(are_sorted);
    hide(orders_by);
    if let means::Plan::Group { aggs, .. } = p {
        let a = aggs[0];
        let keys = a.order->Some_0->Set_0;
        let members = every(rows.len());
        let turn = group_at(at).site;
        let made = opentide_semantics::meaning::agg(w, a);
        let here = opentide_semantics::aggregate::own_scope(made.agg, group_own(at));
        assert(orders_by(w, keys, here, by, good));
        assert(members.no_duplicates());
        lemma_sorted_list(w, a, rows, members, turn, here, value, by, good);
        let out = choose|out| #[trigger]
            are_sorted(opentide_semantics::meaning::by(w, keys), rows, members, value, by, out)
                && each_once(out, members.len()) && values_in_turn(
                w.env,
                made,
                rows,
                members,
                turn,
                here,
            ) == Ok::<Seq<Value>, Stop>(out.map_values(|i: Item| i.value));
        let said = listed_said(made.agg, out.map_values(|i: Item| i.value));
        assert(opentide_semantics::aggregate::aggregate(
            w.env,
            made,
            rows,
            members,
            turn,
            group_own(at),
        ) == Ok::<Value, Stop>(said)) by {
            reveal(opentide_semantics::meaning::agg);
            reveal(opentide_semantics::meaning::says);
            assert(made.agg == a && made.condition is None && made.of is Some);
            let own = opentide_semantics::aggregate::own_scope(a, group_own(at));
            assert(opentide_semantics::aggregate::rows_in(made, rows, members, own) == Ok::<
                Seq<int>,
                Stop,
            >(members));
            assert(values_in_turn(w.env, made, rows, members, turn, own) == Ok::<Seq<Value>, Stop>(
                out.map_values(|i: Item| i.value),
            ));
        }
        assert forall|k: int|
            0 <= k < aggs.len() implies #[trigger] opentide_semantics::aggregate::aggregate(
            w.env,
            opentide_semantics::meaning::agg(w, aggs[k]),
            rows,
            every(rows.len()),
            group_at(at).site,
            group_own(at),
        ) == Ok::<Value, Stop>(seq![said][k]) by {
            assert(k == 0);
        }
        lemma_one_row(w, p, at, rows, seq![said]);
    }
}

/// A scalar subquery whose plan gives one row is worth the column of that row.
pub(in crate::cql) proof fn lemma_scalar_row(
    w: World,
    x: means::Term,
    at: Scope,
    given: Record,
    got: Table,
)
    requires
        x matches means::Term::Scalar(p, c, params) && {
            &&& keys::set(Seq::empty(), sets(w, params), at.part(0)) == Ok::<Record, Stop>(given)
            &&& table(w, *p, Scope { row: Seq::empty(), ..at.part(1).given(given) }) == Ok::<
                Table,
                Stop,
            >(got)
        },
        got.len() == 1,
    ensures
        x matches means::Term::Scalar(p, c, params) && term(w, x, at) == Ok::<Value, Stop>(
            one(column(Value::Map(got[0].row), c)),
        ),
{
    reveal(term);
    reveal(table);
    reveal(sets);
    let site = at.site.at(opentide_semantics::env::Crumb::Part(2));
    let order = picked(w.env, site, 1);
    assert(is_order(order, 1)) by {
        assert(is_order(Seq::new(1, |i: int| i), 1));
    }
    assert(order[0] == 0);
    assert(opentide_semantics::env::shuffled(w.env, site, got)[0] == got[0]);
}

/// The subquery, where it is passed a list, is worth the values of the elements in the order
/// of its aggregate: one item for each element, none after a later one.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_sorted_term(
    w: World,
    x: means::Term,
    at: Scope,
    given: Record,
    each: Text,
    list: Text,
    items: Seq<Value>,
    held: Value,
    value: spec_fn(Record) -> Value,
    by: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        x is Scalar,
        keys::set(Seq::empty(), sets(w, x->Scalar_2), at.part(0)) == Ok::<Record, Stop>(given),
        *x->Scalar_0 matches means::Plan::Group {
            input,
            names,
            keys: group_keys,
            aggs,
            max_groups,
            on_empty,
            ..
        } && {
            &&& names.len() == 0 && group_keys.terms.len() == 0 && max_groups is None
            &&& (on_empty matches Some(e) && taken(w.env, e) is Row)
            &&& aggs.len() == 1
            &&& aggs[0].agg is List && !aggs[0].each && aggs[0].condition is None
            &&& aggs[0].max is None && aggs[0].estimate is None
            &&& (aggs[0].of matches Some(v) && forall|there: Scope|
                #![trigger gives(w, v, there, value(there.row))]
                good(there.row) ==> gives(w, v, there, value(there.row)))
            &&& (aggs[0].order matches Some(means::Choice::Set(order)) && forall|here: Scope|
             #[trigger]
                orders_by(w, order, here, by, good))
            &&& *input is Expand
        },
        x->Scalar_0->Group_input matches means::Plan::Expand {
            input: mapped,
            columns,
            index,
            missing,
            empty,
            ..
        } && {
            &&& columns == seq![(each, each)] && index is None
            &&& taken(w.env, missing) is Drop && taken(w.env, empty) is Drop
            &&& *mapped is Map
        },
        x->Scalar_0->Group_input->Expand_input matches means::Plan::Map {
            input: one_row,
            set,
            keep,
            drop,
        } && {
            &&& keep is None && drop.names.len() == 0 && drop.like.len() == 0 && set.len() == 1
            &&& set[0].0 == each && set[0].1 == means::Term::Param(list)
            &&& (*one_row matches means::Plan::Values { columns: named, rows } && named.len() == 1
                && rows.len() == 1 && rows[0].len() == 1 && rows[0][0] is Const)
        },
        as_map(given).contains_key(list) && as_map(given)[list] == held,
        forall|maps: Maps| #[trigger] elements(held, maps) == items,
        own(each) && forall|i: int| 0 <= i < each.len() ==> each[i] != '.',
        forall|row: Record, i: int|
            0 <= i < items.len() && value_at(row, each) == one(#[trigger] items[i])
                ==> #[trigger] good(row),
    ensures
        x->Scalar_0->Group_aggs[0].order matches Some(means::Choice::Set(order)) && exists|
            rows: Table,
            out: Seq<Item>,
        |
            {
                &&& rows.len() == items.len()
                &&& forall|i: int|
                    0 <= i < items.len() ==> value_at((#[trigger] rows[i]).row, each) == one(
                        items[i],
                    )
                &&& #[trigger] are_sorted(
                    opentide_semantics::meaning::by(w, order),
                    rows,
                    every(rows.len()),
                    value,
                    by,
                    out,
                )
                &&& each_once(out, items.len())
                &&& term(w, x, at) == Ok::<Value, Stop>(
                    one(
                        column(
                            Value::Map(
                                row_said(
                                    x->Scalar_0->Group_aggs,
                                    seq![
                                        listed_said(
                                            opentide_semantics::meaning::agg(
                                                w,
                                                x->Scalar_0->Group_aggs[0],
                                            ).agg,
                                            out.map_values(|i: Item| i.value),
                                        ),
                                    ],
                                ),
                            ),
                            x->Scalar_1,
                        ),
                    ),
                )
            },
{
    hide(are_sorted);
    hide(orders_by);
    hide(listed_said);
    hide(row_said);
    if let means::Term::Scalar(p, c, params) = x {
        let here = Scope { row: Seq::empty(), ..at.part(1).given(given) };
        if let means::Plan::Group { input, .. } = *p {
            if let means::Plan::Expand { input: mapped, .. } = *input {
                let below = here.part(0);
                let bottom = below.part(0);
                assert(bottom.params.contains_key(list) && bottom.params[list] == held);
                lemma_sorted_input(w, *mapped, bottom, each, list, held);
                let first = table(w, *mapped, bottom)->Ok_0;
                assert(first =~= seq![first[0]]);
                lemma_elements_table(w, *input, below, first[0], each, items, held);
                let rows = table(w, *input, below)->Ok_0;
                assert forall|k: int| 0 <= k < rows.len() implies good(#[trigger] rows[k].row) by {
                    assert(value_at(rows[k].row, each) == one(items[k]));
                }
                lemma_sorted_group(w, *p, here, rows, value, by, good);
                let got = table(w, *p, here)->Ok_0;
                lemma_scalar_row(w, x, at, given, got);
            }
        }
    }
}

} // verus!
