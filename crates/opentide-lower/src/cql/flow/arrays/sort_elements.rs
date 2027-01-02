//! The subquery that `array:sort()` reads its elements in order with. [`lemma_elements_table`]
//! is its table before the aggregate: one row for each element, in the place that it has.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use crate::told::expanded::{
    Opening, cell, lemma_count, lemma_expand_tells, lemma_row_is, lists_of, rows_of, spread,
};
#[cfg(verus_keep_ghost)]
use crate::words::{DropKeep, Maps};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, Table, Tuple, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one, value_at};
use vstd::prelude::*;

verus! {

/// An `expand` of a column of one row that holds a list, in place, gives a row for each
/// element, in order, with the element in the column.
pub(in crate::cql) proof fn lemma_elements_table(
    w: World,
    p: means::Plan,
    at: Scope,
    t: Tuple,
    each: Text,
    items: Seq<Value>,
)
    requires
        p matches means::Plan::Expand { input, columns, index, missing, empty, maps }
            && columns == seq![(each, each)] && index is None && taken(w.env, missing) is Drop
            && taken(w.env, empty) is Drop && table(w, *input, at.part(0)) == Ok::<Table, Stop>(
            seq![t],
        ),
        cell(t, each) == Value::List(items),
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
        assert(lists[0] == items);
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

} // verus!
