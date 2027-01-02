//! `array:filter()` of an array that is one column: a `map` sets the list column of the
//! output array to the elements for which the function holds. Every other case is left to
//! the code behind the entry: an array held as fields, a function that is not one of tests
//! that write no field, and a call without `var`.

#[cfg(verus_keep_ghost)]
use super::super::super::arrays::gap::lemma_slice_from;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::merged::{lemma_into_list, merged};
#[cfg(verus_keep_ghost)]
use super::append_fields::{lemma_all_present, lemma_two_lists_worth};
#[cfg(verus_keep_ghost)]
use crate::called::comes_out;
#[cfg(verus_keep_ghost)]
use crate::called::made_call;
#[cfg(verus_keep_ghost)]
use crate::called::{how_many, lemma_call_worth};
use crate::called::{plain_call, size};
#[cfg(verus_keep_ghost)]
use crate::form::Unknown;
#[cfg(verus_keep_ghost)]
use crate::made::term_opens;
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_open_term_taken;
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::arg_written;
use opentide_cql::reading::{
    Arg, Asks, Call, Filter, Given, Kind, Operand, Stage as Written, Step,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::slice;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, present};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed as items_of_value, own, value_at};
use vstd::prelude::*;

use super::super::super::elements::ELEMENTS;
use super::super::super::elements::flat;
use super::super::super::expr::filters;
use super::super::super::names::{bare, listed};
use super::super::super::steps::written::{each_once, given, text_written};
use super::super::super::{DEPTH, Flow, Lowerer};
use crate::called::filtered;
#[cfg(verus_keep_ghost)]
use crate::called::lemma_kept_worth;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Op, Plan, Predicate, Term, Why};
use crate::placed::{self, term};

#[cfg(verus_keep_ghost)]
use super::super::super::all_there;
#[cfg(verus_keep_ghost)]
use super::super::super::elements::holds_elements;
#[cfg(verus_keep_ghost)]
use super::super::super::elements::{gap, lemma_gap};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::Stage;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::appended_nodes::{first_from, lemma_first_from};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::appended_stage::{count_says, of_asked};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::split_nodes::lemma_digits_decimal;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::split_written::lemma_others;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::split_written::{
    holds_parts, lemma_column_of_the_name, lemma_element_name, lemma_parts_set, lemma_still_sound,
    list_set,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::lemma_columns_apart;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::{lemma_flat_one, lemma_lists, lemma_reads, list_in};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::fields::nth as nth_of;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::maps::{
    does_as, is_behind, last_of, lemma_mapped, lemma_sets, says_map, then_holds,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sets::lemma_as_flows;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::ways::{all_own, columns, lemma_by_keys};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{
    Shape, alike, asked, behind, changes, each_by, event_of, fit, flat as flat_value, is_row,
    sound, vendors, worth_there,
};
#[cfg(verus_keep_ghost)]
use super::super::super::lemma_list_columns_of;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{
    Asked, Layout, bound, column_of, field, item, list_column, list_of, passes_condition, read,
};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{element, element_field, unsaid_value};
#[cfg(verus_keep_ghost)]
use super::super::super::seen::lemma_field_seen;
#[cfg(verus_keep_ghost)]
use super::super::super::seen::{Place, lemma_seen, one_string};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::arrays::{
    array_filter_means, array_in, array_means, but_for_the_name, capture_free, filter_args,
    filter_does, parts_written, plain_test, read_test, unnumbered,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::arrays::{
    but_for_the_array, filtered_as_a_whole, longer_than_read,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::parsed::row_asked;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::{rows_asked, spelled};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::rows::{self, passing as passing_of, written};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Event, nth, set, there};
#[cfg(verus_keep_ghost)]
use super::super::staged;
#[cfg(verus_keep_ghost)]
use super::append_fields::{compares, compares_to, counts_first, int_meets, op_of};
#[cfg(verus_keep_ghost)]
use crate::made::says_term;
#[cfg(verus_keep_ghost)]
use crate::made::{says, says_plan};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_all, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::tells;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_settle_tells, true_when, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

verus! {

/// What the column of a list holds, of each row.
#[cfg(verus_keep_ghost)]
pub(super) type Says = spec_fn(Asked) -> Value;

/// What a stage asks of an event and the one behind it.
#[cfg(verus_keep_ghost)]
pub(super) type Does = spec_fn(Ground, Event, Event) -> bool;

/// What the meaning reads of the row's list column, as the elements of the array.
pub(in crate::cql) open spec fn elements_of(q: Asked, array: Text) -> Seq<Value> {
    if read(q, list_column(array)) is Missing {
        Seq::empty()
    } else {
        items_of_value(read(q, list_column(array)))
    }
}

/// The elements of the list that a column holds: none where it holds nothing.
pub(in crate::cql) open spec fn held(raw: Value) -> Seq<Value> {
    if raw is Missing {
        Seq::empty()
    } else {
        items_of_value(raw)
    }
}

/// The elements of the column of a row, as it reads.
pub(in crate::cql) proof fn lemma_column_reads(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    array: Text,
)
    requires
        sound(g, query, cols, row),
        cols.lists.contains(list_column(array)),
    ensures
        elements_of(asked(g, query, cols, row), array) == held(value_at(row, list_column(array))),
        flat_items(elements_of(asked(g, query, cols, row), array)),
{
    let c = list_column(array);
    lemma_column_of_the_name(array);
    lemma_reads(g, query, cols, row, c);
    lemma_one_flat(value_at(row, c));
}

/// Whether the function holds for an element.
spec fn holds_for(q: Asked, var: Text, function: Arg, depth: nat) -> spec_fn(Value) -> bool {
    |v: Value| passes_condition(bound(q, var, v), function, depth)
}

/// A `map` of the one column of an array sets that column alone.
pub(super) proof fn lemma_one_column(
    row: Record,
    new: Record,
    of: Seq<(String, crate::form::Term)>,
    to: Text,
    v: Value,
)
    requires
        of.len() == 1,
        of[0].0@ == list_column(to),
        is_behind(row, new, of, seq![v], None, Seq::empty()),
    ensures
        list_set(row, new, to, v),
{
    let set = of.map_values(|one: (String, crate::form::Term)| one.0@);
    assert(set =~= seq![list_column(to)]);
    assert forall|c: Text| #[trigger]
        value_at(new, c) == if c == list_column(to) {
            v
        } else {
            value_at(row, c)
        } by {
        assert(value_at(new, c) == then_holds(row, set, seq![v], None, Seq::empty(), c));
        reveal_with_fuel(last_of, 3);
        assert(set.drop_last() =~= Seq::empty());
    }
}

/// The values of an array that is one column end where the list does.
pub(in crate::cql) proof fn lemma_reads_column(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    array: Text,
)
    requires
        sound(g, query, cols, row),
        cols.lists.contains(list_column(array)),
        !unnumbered(event_of(g, query, cols, row), array),
    ensures
        rows::reads(
            event_of(g, query, cols, row),
            array,
            elements_of(asked(g, query, cols, row), array),
        ),
        elements_of(asked(g, query, cols, row), array).len() <= i64::MAX,
        flat_items(elements_of(asked(g, query, cols, row), array)),
{
    let q = asked(g, query, cols, row);
    let x = event_of(g, query, cols, row);
    let items = elements_of(q, array);
    lemma_column_reads(g, query, cols, row, array);
    if items.len() > i64::MAX {
        lemma_element_read(g, query, cols, row, array, i64::MAX as nat);
        assert(x(nth(array, i64::MAX as nat)) == items[i64::MAX as int]);
        assert(there(x(nth(array, i64::MAX as nat))));
    }
    assert forall|i: int| 0 <= i < items.len() implies there(#[trigger] items[i]) && items[i] == x(
        nth(array, i as nat),
    ) by {
        lemma_element_read(g, query, cols, row, array, i as nat);
    }
    lemma_element_read(g, query, cols, row, array, items.len());
}

/// Each is a value that a field holds, and there.
pub(in crate::cql) open spec fn flat_items(items: Seq<Value>) -> bool {
    forall|i: int|
        0 <= i < items.len() ==> !(#[trigger] items[i] is Map) && !(items[i] is List) && !(
        items[i] is Missing)
}

/// A flat value reads as one with the same elements.
proof fn lemma_one_flat(raw: Value)
    requires
        flat_value(raw),
    ensures
        flat_items(held(raw)),
        opentide_semantics::value::one(raw) is Missing <==> raw is Missing,
        !(raw is Missing) ==> items_of_value(opentide_semantics::value::one(raw)) == items_of_value(
            raw,
        ),
{
    reveal_with_fuel(opentide_semantics::value::one, 3);
    if let Value::List(items) = raw {
        if items.len() == 1 {
            assert(!(items[0] is List) && !(items[0] is Missing));
            assert(items_of_value(items[0]) =~= items);
        }
    }
}

/// What the field of an element of such a row holds.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_element_read(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    array: Text,
    i: nat,
)
    requires
        sound(g, query, cols, row),
        cols.lists.contains(list_column(array)),
    ensures
        event_of(g, query, cols, row)(nth(array, i)) == if i < elements_of(
            asked(g, query, cols, row),
            array,
        ).len() && i <= i64::MAX {
            elements_of(asked(g, query, cols, row), array)[i as int]
        } else {
            Value::Missing
        },
{
    let q = asked(g, query, cols, row);
    let name = nth(array, i);
    let c = list_column(array);
    let raw = value_at(row, c);
    lemma_element_name(array, i);
    assert(flat_value(raw)) by {
        lemma_column_of_the_name(array);
    }
    lemma_column_reads(g, query, cols, row, array);
    let items = held(raw);
    assert(cols.elements == Map::<Text, Text>::empty());
    assert(list_of(q, name) == Some(array));
    lemma_lists(g, query, cols, row, array);
    if i <= i64::MAX {
        assert(field(q, name) == item(q, array, i));
        let at = Value::Int(i as int);
        reveal_with_fuel(opentide_semantics::value::one, 2);
        assert(opentide_semantics::value::one(at) == at);
        assert(opentide_semantics::number::whole(at) == Some(i as int)) by {
            assert(i as int / 1 == i && i as int % 1 == 0);
        }
        if i < items.len() {
            assert(get(raw, at) == items[i as int]);
            lemma_flat_one(items[i as int]);
        } else {
            assert(get(raw, at) is Missing);
        }
    }
}

/// An event with parts written to an array, which is alike one where no element past them
/// stays, is that one but for the name of the array.
#[verifier::spinoff_prover]
proof fn lemma_in_place(x: Event, parted: Event, y: Event, to: Text, kept: Seq<Value>)
    requires
        alike(parted, y),
        parts_written(x, parted, to, kept),
        forall|name: Text|
            name.len() > 0 && name != to + seq!['[', ']'] ==> #[trigger] y(name) == written(
                x,
                to,
                0,
                kept,
                false,
            )(name),
    ensures
        but_for_the_name(written(x, to, 0, kept, false), parted, to),
{
    let wrote = written(x, to, 0, kept, false);
    let whole = to + seq!['[', ']'];
    let stays = choose|stays: bool|
        forall|n: Text|
            n != whole ==> #[trigger] parted(n) == (#[trigger] written(x, to, 0, kept, stays))(n);
    assert forall|name: Text| name != whole implies #[trigger] parted(name) == wrote(name) by {
        if name.len() > 0 {
            assert(parted(name) == y(name));
        } else {
            assert forall|i: nat| name != #[trigger] nth(to, i) by {
                lemma_element_name(to, i);
            }
            assert(parted(name) == written(x, to, 0, kept, stays)(name));
        }
    }
}

/// A row with the kept ones of the values read is what the meaning asks behind the one
/// before, where the array is not one with more elements than are read.
proof fn lemma_kept_written(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    depth: nat,
    array: Text,
    var: Text,
    to: Text,
    function: Arg,
    at: ByteSpan,
    items: Seq<Value>,
)
    requires
        sound(g, query, cols, row),
        to == array,
        rows::reads(event_of(g, query, cols, row), array, items),
        items.len() <= i64::MAX,
        flat_items(items),
        !longer_than_read(cols, event_of(g, query, cols, row), array, to),
        list_set(
            row,
            new,
            to,
            Value::List(
                items.filter(holds_for(asked(g, query, cols, row), var, function, depth + 1)),
            ),
        ),
    ensures
        sound(g, query, list_in(cols, to), new),
        exists|made: Event| #[trigger]
            filter_does(query, cols, depth, array, var, to, function, at)(
                g,
                event_of(g, query, cols, row),
                made,
            ) && alike(made, event_of(g, query, list_in(cols, to), new)),
{
    let q = asked(g, query, cols, row);
    let x = event_of(g, query, cols, row);
    let y = event_of(g, query, list_in(cols, to), new);
    let hold = holds_for(q, var, function, depth + 1);
    let kept = items.filter(hold);
    let v = Value::List(kept);
    assert(flat_value(v)) by {
        assert forall|i: int| 0 <= i < kept.len() implies !(#[trigger] kept[i] is Map) && !(
        kept[i] is List) && !(kept[i] is Missing) by {
            assert(kept.contains(kept[i]));
            items.lemma_filter_contains_rev(hold, kept[i]);
        }
    }
    items.lemma_filter_len(hold);
    assert(holds_parts(v, kept));
    lemma_parts_set(g, query, cols, row, new, to, v, kept);
    let does = filter_does(query, cols, depth, array, var, to, function, at);
    let parted = choose|parted: Event| #[trigger]
        parts_written(x, parted, to, kept) && alike(parted, y);
    // In place, none of the old elements stays.
    let wrote = written(x, to, 0, kept, false);
    lemma_in_place(x, parted, y, to, kept);
    let e = |e: Event| passes_condition(bound(q, var, e(var)), function, depth + 1);
    assert(passing_of(x, items, var, e) =~= kept) by {
        assert((|v: Value| e(set(x, var, v))) =~= hold) by {
            assert forall|v: Value| #[trigger] e(set(x, var, v)) == hold(v) by {
                assert(set(x, var, v)(var) == v);
            }
        }
    }
    assert(rows::array_filter(rows_asked(g), x, array, var, e, to, wrote));
    assert(but_for_the_name(wrote, parted, to));
    assert(is_row(g, q, x) && row_asked(g, query, cols, x, q));
    assert(does(g, x, parted));
}

/// What a filter keeps of values that a field holds are such values.
proof fn lemma_filtered_flat(items: Seq<Value>, hold: spec_fn(Value) -> bool)
    requires
        flat_items(items),
    ensures
        flat_items(items.filter(hold)),
{
    let kept = items.filter(hold);
    assert forall|i: int| 0 <= i < kept.len() implies !(#[trigger] kept[i] is Map) && !(
    kept[i] is List) && !(kept[i] is Missing) by {
        assert(kept.contains(kept[i]));
        items.lemma_filter_contains_rev(hold, kept[i]);
    }
}

/// The same into another list column, where what it holds past the kept ones may stay.
#[verifier::spinoff_prover]
proof fn lemma_filter_into(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    depth: nat,
    array: Text,
    var: Text,
    to: Text,
    function: Arg,
    at: ByteSpan,
)
    requires
        sound(g, query, cols, row),
        to != array,
        cols.lists.contains(list_column(array)),
        cols.lists.contains(list_column(to)),
        list_set(
            row,
            new,
            to,
            Value::List(
                {
                    let q = asked(g, query, cols, row);
                    let k = elements_of(q, array).filter(holds_for(q, var, function, depth + 1));
                    if crate::told::second(q.env, "cql:eval_target"@) || k.len() > i64::MAX {
                        k
                    } else {
                        merged(k, elements_of(q, to))
                    }
                },
            ),
        ),
    ensures
        sound(g, query, list_in(cols, to), new),
        exists|made: Event| #[trigger]
            filter_does(query, cols, depth, array, var, to, function, at)(
                g,
                event_of(g, query, cols, row),
                made,
            ) && alike(made, event_of(g, query, list_in(cols, to), new)),
{
    let q = asked(g, query, cols, row);
    let x = event_of(g, query, cols, row);
    let y = event_of(g, query, list_in(cols, to), new);
    let items = elements_of(q, array);
    let hold = holds_for(q, var, function, depth + 1);
    let kept = items.filter(hold);
    lemma_column_reads(g, query, cols, row, array);
    lemma_column_reads(g, query, cols, row, to);
    lemma_filtered_flat(items, hold);
    items.lemma_filter_len(hold);
    let stays = rows::stays(rows_asked(g), array, to);
    assert(stays == !crate::told::second(q.env, "cql:eval_target"@));
    if unnumbered(x, array) || stays && unnumbered(x, to) {
        let old = elements_of(q, to);
        let all = if stays && kept.len() <= i64::MAX {
            merged(kept, old)
        } else {
            kept
        };
        assert(flat_items(all)) by {
            assert forall|i: int| 0 <= i < all.len() implies !(#[trigger] all[i] is Map) && !(
            all[i] is List) && !(all[i] is Missing) by {
                if i >= kept.len() {
                    assert(all[i] == old[old.len() - (all.len() - i)]);
                } else {
                    assert(all[i] == kept[i]);
                }
            }
        }
        lemma_still_sound(g, query, cols, row, new, to, Value::List(all));
        assert(filter_does(query, cols, depth, array, var, to, function, at)(g, x, y));
    } else {
        lemma_reads_column(g, query, cols, row, array);
        assert(kept.len() <= i64::MAX);
        lemma_into_list(g, query, cols, row, new, to, kept, stays);
        let wrote = written(x, to, 0, kept, stays);
        let parted = choose|made: Event| #[trigger]
            but_for_the_name(wrote, made, to) && alike(made, y);
        let e = |e: Event| passes_condition(bound(q, var, e(var)), function, depth + 1);
        assert(passing_of(x, items, var, e) =~= kept) by {
            assert((|v: Value| e(set(x, var, v))) =~= hold) by {
                assert forall|v: Value| #[trigger] e(set(x, var, v)) == hold(v) by {
                    assert(set(x, var, v)(var) == v);
                }
            }
        }
        assert(rows::array_filter(rows_asked(g), x, array, var, e, to, wrote)) by {
            assert(rows::reads(x, array, items));
        }
        assert(but_for_the_name(wrote, parted, to));
        assert(is_row(g, q, x) && row_asked(g, query, cols, x, q));
        assert(filter_does(query, cols, depth, array, var, to, function, at)(g, x, parted));
    }
}

/// The event of such a row is what the meaning asks behind the one before.
proof fn lemma_filter_gives(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    depth: nat,
    array: Text,
    var: Text,
    to: Text,
    function: Arg,
    at: ByteSpan,
)
    requires
        sound(g, query, cols, row),
        to == array,
        cols.lists.contains(list_column(array)),
        list_set(
            row,
            new,
            to,
            Value::List(
                elements_of(asked(g, query, cols, row), array).filter(
                    holds_for(asked(g, query, cols, row), var, function, depth + 1),
                ),
            ),
        ),
    ensures
        sound(g, query, list_in(cols, to), new),
        exists|made: Event| #[trigger]
            filter_does(query, cols, depth, array, var, to, function, at)(
                g,
                event_of(g, query, cols, row),
                made,
            ) && alike(made, event_of(g, query, list_in(cols, to), new)),
{
    let q = asked(g, query, cols, row);
    let x = event_of(g, query, cols, row);
    let y = event_of(g, query, list_in(cols, to), new);
    let items = elements_of(q, array);
    let hold = holds_for(q, var, function, depth + 1);
    let kept = items.filter(hold);
    let v = Value::List(kept);
    lemma_column_reads(g, query, cols, row, array);
    if unnumbered(x, array) {
        assert(flat_value(v)) by {
            assert forall|i: int| 0 <= i < kept.len() implies !(#[trigger] kept[i] is Map) && !(
            kept[i] is List) && !(kept[i] is Missing) by {
                assert(kept.contains(kept[i]));
                items.lemma_filter_contains_rev(hold, kept[i]);
            }
        }
        lemma_still_sound(g, query, cols, row, new, to, v);
        assert(filter_does(query, cols, depth, array, var, to, function, at)(g, x, y));
    } else {
        lemma_reads_column(g, query, cols, row, array);
        lemma_kept_written(g, query, cols, row, new, depth, array, var, to, function, at, items);
    }
}

/// Whether a filter has no regular expression ([`capture_free`]).
spec fn no_step_writes(steps: Seq<Step>, n: int) -> bool {
    forall|i: int| 0 <= i < n ==> plain_test(#[trigger] steps[i])
}

/// The values of an array held as fields: those before the first index that has none.
pub(super) open spec fn held_items(q: Asked, array: Text) -> Seq<Value> {
    Seq::new(first_from(of_asked(q), array, 0), |i: int| field(q, nth(array, i as nat)))
}

/// What the list column of the output array holds of an array held as fields: LogScale's
/// The same into another list column, where what that holds past the kept ones may stay.
spec fn fields_into(
    q: Asked,
    array: Text,
    var: Text,
    function: Arg,
    depth: nat,
    at: ByteSpan,
    to: Text,
) -> Value {
    if first_from(of_asked(q), array, 0) == 17 {
        unsaid_value(q, "array:filter"@, at)
    } else {
        let k = held_items(q, array).filter(holds_for(q, var, function, depth));
        Value::List(
            if crate::told::second(q.env, "cql:eval_target"@) || k.len() > i64::MAX {
                k
            } else {
                merged(k, elements_of(q, to))
            },
        )
    }
}

/// answer where the array has more elements than are read.
spec fn fields_kept(
    q: Asked,
    array: Text,
    var: Text,
    function: Arg,
    depth: nat,
    at: ByteSpan,
) -> Value {
    if first_from(of_asked(q), array, 0) == 17 {
        unsaid_value(q, "array:filter"@, at)
    } else {
        Value::List(held_items(q, array).filter(holds_for(q, var, function, depth)))
    }
}

/// A list of the array's elements, which has no gap, is those values where the array has
/// no more elements than are read.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_held_items(q: Asked, array: Text, v: Value)
    requires
        array.len() > 0,
        !q.cols.lists.contains(list_column(array)),
        holds_elements(q, array, v),
        gap(items_of_value(v), 0) == items_of_value(v).len(),
        first_from(of_asked(q), array, 0) <= 16,
        forall|name: Text| one_string(#[trigger] field(q, name)),
    ensures
        items_of_value(v) == held_items(q, array),
{
    hide(field);
    let l = items_of_value(v);
    let x = of_asked(q);
    let n = first_from(x, array, 0);
    lemma_first_from(x, array, 0);
    lemma_gap(l, 0);
    assert forall|i: int| 0 <= i < n implies there(field(q, #[trigger] element_field(array, i)))
        && element_field(array, i) == nth(array, i as nat) by {
        lemma_digits_decimal(i as nat);
        assert(there(x(nth(array, i as nat))));
    }
    lemma_digits_decimal(n);
    assert(element_field(array, n as int) == nth(array, n));
    assert(nth(array, n).len() > 0);
    assert(!there(field(q, element_field(array, n as int))));
    assert forall|i: int| 0 <= i < l.len() implies i < n && #[trigger] l[i] == field(
        q,
        nth(array, i as nat),
    ) by {
        assert(!(l[i] is Missing));
        assert(there(l[i]));
        assert(element(q, array, i) == Some(l[i]));
        assert(0 <= i < 16);
        if i >= n {
            assert(there(field(q, element_field(array, n as int))));
        }
        assert(element_field(array, i) == nth(array, i as nat));
    }
    if l.len() < n {
        let k = l.len() as int;
        assert(element(q, array, k) is None);
        assert(k < 16);
        assert forall|j: int| 0 <= j <= k implies there(
            field(q, #[trigger] element_field(array, j)),
        ) by {
            assert(j < n);
            assert(there(x(nth(array, j as nat))));
            lemma_digits_decimal(j as nat);
            assert(element_field(array, j) == nth(array, j as nat));
        }
        assert(element(q, array, k) is Some);
    }
    if l.len() > n {
        let i = n as int;
        assert(l[i] == field(q, nth(array, i as nat)) && i < n);
    }
    assert(l.len() == n);
    assert(l =~= held_items(q, array));
}

/// An event with more elements than are read is one whose count is past the last.
pub(super) proof fn lemma_longer(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    array: Text,
    to: Text,
)
    requires
        array.len() > 0,
        !cols.lists.contains(list_column(array)),
        !cols.lists.contains(list_column(to)),
    ensures
        longer_than_read(cols, event_of(g, query, cols, row), array, to) <==> first_from(
            of_asked(asked(g, query, cols, row)),
            array,
            0,
        ) == 17,
{
    let q = asked(g, query, cols, row);
    let x = event_of(g, query, cols, row);
    let o = of_asked(q);
    let n = first_from(o, array, 0);
    lemma_first_from(o, array, 0);
    assert forall|i: nat| i <= 16 implies x(#[trigger] nth(array, i)) == o(nth(array, i)) by {
        lemma_digits_decimal(i);
    }
    if n == 17 {
        assert forall|i: nat| i <= ELEMENTS implies there(x(#[trigger] nth(array, i))) by {
            assert(there(o(nth(array, i))));
        }
    } else {
        assert(!there(x(nth(array, n))));
    }
}

/// LogScale's answer, one string, written to the column of the output array.
pub(super) proof fn lemma_asked_written(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    to: Text,
    v: Value,
)
    requires
        sound(g, query, cols, row),
        list_set(row, new, to, v),
        !(v is List),
        !(v is Map),
    ensures
        sound(g, query, list_in(cols, to), new),
        exists|made: Event| #[trigger]
            filtered_as_a_whole(event_of(g, query, cols, row), made, to, v) && alike(
                made,
                event_of(g, query, list_in(cols, to), new),
            ),
{
    let after = list_in(cols, to);
    let (x, y) = (event_of(g, query, cols, row), event_of(g, query, after, new));
    let made = |name: Text|
        if name.len() == 0 {
            x(name)
        } else {
            y(name)
        };
    assert(flat_value(v));
    lemma_still_sound(g, query, cols, row, new, to, v);
    lemma_others(g, query, cols, row, new, to, v);
    assert(but_for_the_array(x, made, to));
    let c = list_column(to);
    let p = asked(g, query, after, new);
    lemma_column_of_the_name(to);
    assert(after.lists.contains(c));
    lemma_reads(g, query, after, new, c);
    assert(value_at(new, c) == v);
    reveal_with_fuel(opentide_semantics::value::one, 3);
    assert(read(p, c) == v);
    assert forall|k: nat| k < ELEMENTS implies made(#[trigger] nth(to, k))
        == opentide_semantics::value::one(get(v, Value::Int(k as int))) by {
        lemma_element_name(to, k);
        lemma_element_read(g, query, after, new, to, k);
        let items = elements_of(p, to);
        if !(v is Missing) {
            assert(items =~= seq![v]);
        }
    }
    assert(filtered_as_a_whole(x, made, to, v));
    assert(alike(made, y));
}

/// An array that is held as fields, filtered into another list column.
#[verifier::spinoff_prover]
proof fn lemma_fields_into(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    depth: nat,
    array: Text,
    var: Text,
    to: Text,
    function: Arg,
    at: ByteSpan,
)
    requires
        sound(g, query, cols, row),
        to != array,
        vendors(g),
        array.len() > 0,
        !cols.lists.contains(list_column(array)),
        cols.lists.contains(list_column(to)),
        list_set(
            row,
            new,
            to,
            fields_into(asked(g, query, cols, row), array, var, function, depth + 1, at, to),
        ),
    ensures
        sound(g, query, list_in(cols, to), new),
        exists|made: Event| #[trigger]
            filter_does(query, cols, depth, array, var, to, function, at)(
                g,
                event_of(g, query, cols, row),
                made,
            ) && alike(made, event_of(g, query, list_in(cols, to), new)),
{
    let q = asked(g, query, cols, row);
    let x = event_of(g, query, cols, row);
    let y = event_of(g, query, list_in(cols, to), new);
    let o = of_asked(q);
    let n = first_from(o, array, 0);
    lemma_first_from(o, array, 0);
    lemma_longer(g, query, cols, row, array, array);
    assert(is_row(g, q, x) && row_asked(g, query, cols, x, q));
    let does = filter_does(query, cols, depth, array, var, to, function, at);
    if n == 17 {
        let v = unsaid_value(q, "array:filter"@, at);
        reveal_with_fuel(opentide_semantics::value::one, 3);
        assert(!(v is List) && !(v is Map));
        lemma_asked_written(g, query, cols, row, new, to, v);
        let made = choose|made: Event| #[trigger]
            filtered_as_a_whole(x, made, to, v) && alike(made, y);
        assert(does(g, x, made));
    } else {
        let items = held_items(q, array);
        assert forall|i: nat| i <= 16 implies x(#[trigger] nth(array, i)) == field(
            q,
            nth(array, i),
        ) by {
            lemma_digits_decimal(i);
        }
        assert forall|i: int| 0 <= i < items.len() implies there(#[trigger] items[i]) && items[i]
            == x(nth(array, i as nat)) && !(items[i] is Map) && !(items[i] is List) by {
            assert(there(o(nth(array, i as nat))));
            lemma_digits_decimal(i as nat);
            assert(cols.elements == Map::<Text, Text>::empty());
            super::super::super::columns::lemma_field_one_string(q, nth(array, i as nat));
        }
        assert(!there(x(nth(array, items.len())))) by {
            assert(!there(o(nth(array, n))));
        }
        assert(rows::reads(x, array, items));
        let hold = holds_for(q, var, function, depth + 1);
        let kept = items.filter(hold);
        assert(flat_items(items));
        lemma_filtered_flat(items, hold);
        items.lemma_filter_len(hold);
        assert(kept.len() <= i64::MAX);
        lemma_column_reads(g, query, cols, row, to);
        let stays = rows::stays(rows_asked(g), array, to);
        assert(stays == !crate::told::second(q.env, "cql:eval_target"@));
        if stays && unnumbered(x, to) {
            let old = elements_of(q, to);
            let all = merged(kept, old);
            assert(flat_items(all)) by {
                assert forall|i: int| 0 <= i < all.len() implies !(#[trigger] all[i] is Map) && !(
                all[i] is List) && !(all[i] is Missing) by {
                    if i >= kept.len() {
                        assert(all[i] == old[old.len() - (all.len() - i)]);
                    } else {
                        assert(all[i] == kept[i]);
                    }
                }
            }
            lemma_still_sound(g, query, cols, row, new, to, Value::List(all));
            assert(does(g, x, y));
        } else {
            lemma_into_list(g, query, cols, row, new, to, kept, stays);
            let wrote = written(x, to, 0, kept, stays);
            let parted = choose|made: Event| #[trigger]
                but_for_the_name(wrote, made, to) && alike(made, y);
            let e = |e: Event| passes_condition(bound(q, var, e(var)), function, depth + 1);
            assert(passing_of(x, items, var, e) =~= kept) by {
                assert((|v: Value| e(set(x, var, v))) =~= hold) by {
                    assert forall|v: Value| #[trigger] e(set(x, var, v)) == hold(v) by {
                        assert(set(x, var, v)(var) == v);
                    }
                }
            }
            assert(rows::array_filter(rows_asked(g), x, array, var, e, to, wrote)) by {
                assert(rows::reads(x, array, items));
            }
            assert(but_for_the_name(wrote, parted, to));
            assert(does(g, x, parted));
        }
    }
}

/// The event of such a row is what the meaning asks behind the one before.
proof fn lemma_fields_gives(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    depth: nat,
    array: Text,
    var: Text,
    to: Text,
    function: Arg,
    at: ByteSpan,
)
    requires
        sound(g, query, cols, row),
        to == array,
        vendors(g),
        array.len() > 0,
        !cols.lists.contains(list_column(array)),
        !cols.lists.contains(list_column(to)),
        list_set(
            row,
            new,
            to,
            fields_kept(asked(g, query, cols, row), array, var, function, depth + 1, at),
        ),
    ensures
        sound(g, query, list_in(cols, to), new),
        exists|made: Event| #[trigger]
            filter_does(query, cols, depth, array, var, to, function, at)(
                g,
                event_of(g, query, cols, row),
                made,
            ) && alike(made, event_of(g, query, list_in(cols, to), new)),
{
    let q = asked(g, query, cols, row);
    let x = event_of(g, query, cols, row);
    let y = event_of(g, query, list_in(cols, to), new);
    let o = of_asked(q);
    let n = first_from(o, array, 0);
    lemma_first_from(o, array, 0);
    lemma_longer(g, query, cols, row, array, to);
    assert(is_row(g, q, x) && row_asked(g, query, cols, x, q));
    if n == 17 {
        let v = unsaid_value(q, "array:filter"@, at);
        reveal_with_fuel(opentide_semantics::value::one, 3);
        assert(!(v is List) && !(v is Map));
        lemma_asked_written(g, query, cols, row, new, to, v);
        let made = choose|made: Event| #[trigger]
            filtered_as_a_whole(x, made, to, v) && alike(made, y);
        assert(filter_does(query, cols, depth, array, var, to, function, at)(g, x, made));
    } else {
        let items = held_items(q, array);
        assert forall|i: nat| i <= 16 implies x(#[trigger] nth(array, i)) == field(
            q,
            nth(array, i),
        ) by {
            lemma_digits_decimal(i);
        }
        assert forall|i: int| 0 <= i < items.len() implies there(#[trigger] items[i]) && items[i]
            == x(nth(array, i as nat)) && !(items[i] is Map) && !(items[i] is List) by {
            assert(there(o(nth(array, i as nat))));
            lemma_digits_decimal(i as nat);
            assert(cols.elements == Map::<Text, Text>::empty());
            super::super::super::columns::lemma_field_one_string(q, nth(array, i as nat));
        }
        assert(!there(x(nth(array, items.len())))) by {
            assert(!there(o(nth(array, n))));
        }
        assert(rows::reads(x, array, items));
        lemma_kept_written(g, query, cols, row, new, depth, array, var, to, function, at, items);
    }
}

} // verus!

/// Whether a filter has no regular expression.
#[verus_spec(r =>
    requires
        depth <= DEPTH,
    ensures
        r ==> capture_free(*filter, depth as nat),
    decreases DEPTH - depth,
)]
fn without_regex(filter: &Filter, depth: usize) -> bool {
    if depth >= DEPTH {
        return false;
    }
    match &filter.is {
        Asks::And(of) | Asks::Or(of) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    depth < DEPTH,
                    i <= of@.len(),
                    forall|j: int| 0 <= j < i ==> capture_free(#[trigger] of@[j], depth as nat + 1),
                decreases of@.len() - i,
            ))]
            while i < of.len() {
                if !without_regex(&of[i], depth + 1) {
                    return false;
                }
                i += 1;
            }
            true
        }
        Asks::Not(of) => without_regex(of, depth + 1),
        Asks::Field(c) => !matches!(c.value, Operand::Regex(_)),
        Asks::Free(o) => !matches!(o, Operand::Regex(_)),
        Asks::Bool(_) => true,
        _ => false,
    }
}

/// Whether a stage of a function is a test that writes no field.
#[verus_spec(r => ensures r ==> plain_test(*step))]
pub(super) fn writes_none(step: &Step) -> bool {
    match &step.is {
        Written::Filter(filter) => without_regex(filter, 0),
        Written::Call(call) | Written::Not(call) => {
            filters(call.name.as_str()) && call.name.as_str() != "regex"
        }
        _ => false,
    }
}

/// Whether the function is one of tests that the meaning reads.
#[verus_spec(r => ensures r ==> read_test(*function))]
fn of_tests(function: &Arg) -> bool {
    let Given::Expr(expr) = &function.is else {
        return false;
    };
    match &expr.is {
        Kind::Subquery(Some(pipeline)) => {
            let steps = pipeline.steps.as_slice();
            let n = steps.len();
            if n == 0
                || !matches!(
                    &steps[n - 1].is,
                    Written::Filter(_) | Written::Call(_) | Written::Not(_)
                )
            {
                return false;
            }
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n == steps@.len(),
                    n > 0,
                    i <= n - 1,
                    no_step_writes(steps@, i as int),
                decreases n - i,
            ))]
            while i < n - 1 {
                if !writes_none(&steps[i]) {
                    return false;
                }
                i += 1;
            }
            true
        }
        Kind::Call(call) => filters(call.name.as_str()),
        _ => false,
    }
}

/// The array, the name of an element, the output array and the function of a call of this
/// form.
#[verus_spec(r =>
    ensures
        r matches Some((array, var, to, function)) ==> filter_args(*call) == Some((array@, var@, to@, *function))
            && var@.len() > 0,
)]
fn filter_asked(call: &Call) -> Option<(String, String, String, &Arg)> {
    let parameters = ["array", "asArray", "function", "var"];
    if call.stray || !each_once(call, &parameters) {
        return None;
    }
    let array = given(call, "array")?;
    let name = flat(text_written(array)?.as_str())?;
    let function = given(call, "function")?;
    if !of_tests(function) {
        return None;
    }
    let var = bare(text_written(given(call, "var")?)?.as_str());
    if var.as_str().unicode_len() == 0 {
        return None;
    }
    let to = match given(call, "asArray") {
        Some(other) => flat(text_written(other)?.as_str())?,
        None => name.clone(),
    };
    proof! {
        assert(parameters@.map_values(|one: &str| one@) =~= seq!["array"@, "asArray"@, "function"@, "var"@]);
        assert(array_in(*array) == Some(name@));
    }
    Some((name, var, to, function))
}

verus! {

/// What the list of some values with the rest of another behind them is: where they are
/// more than a number counts, they stand alone.
pub(in crate::cql) open spec fn behind_value(k: Seq<Value>, items: Seq<Value>) -> Seq<Value> {
    if k.len() > i64::MAX {
        k
    } else {
        merged(k, items)
    }
}

/// `list_concat` of a value and of the `slice` of a list behind as many of its elements is
/// worth [`behind_value`].
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_rest_worth(
    w: World,
    s: Scope,
    old: Term,
    count: Term,
    cut: Term,
    first: Term,
    rest: Term,
    joined: Term,
    both: Term,
    from: Value,
    items: Seq<Value>,
    f: Value,
    k: Seq<Value>,
)
    requires
        made_call(cut, means::Function::Slice, seq![old, count]),
        made_call(joined, means::Function::ListConcat, seq![first, rest]),
        forall|x: means::Term| #[trigger]
            says_term(rest.formal(), x) ==> says_term(cut.formal(), x),
        forall|x: means::Term| #[trigger]
            says_term(both.formal(), x) ==> says_term(joined.formal(), x),
        !(from is Missing),
        items_of_value(from) == items,
        !(f is Missing),
        items_of_value(f) == k,
        flat_items(k),
        flat_items(items),
        worth(w, old, s, from),
        worth(w, count, s, how_many(f)),
        worth(w, first, s, f),
    ensures
        worth(w, both, s, Value::List(behind_value(k, items))),
{
    let many = how_many(f);
    let skipped = if k.len() < items.len() {
        k.len() as int
    } else {
        items.len() as int
    };
    let tail = if k.len() <= i64::MAX {
        Value::List(items.skip(skipped))
    } else {
        Value::Missing
    };
    if k.len() <= i64::MAX {
        assert(many == Value::Int(k.len() as int));
        assert(slice(items, k.len() as int, None) =~= items.skip(skipped));
        lemma_slice_from(w.env, from, k.len() as int);
    } else {
        assert(many is Missing);
        lemma_slice_of_none(w.env, from);
    }
    let cut_of = seq![old, count];
    assert forall|i: int| 0 <= i < cut_of.len() implies worth(
        w,
        #[trigger] cut_of[i],
        s,
        seq![from, many][i],
    ) by {}
    lemma_call_worth(w, cut, means::Function::Slice, cut_of, s, seq![from, many], tail);
    assert(worth(w, rest, s, tail));
    lemma_two_lists_worth(w, joined, seq![first, rest], s, f, tail);
    let all = if k.len() <= i64::MAX {
        merged(k, items)
    } else {
        k
    };
    assert(present(k + items_of_value(tail)) =~= all) by {
        if k.len() <= i64::MAX {
            assert(all == k + items.skip(skipped));
            assert forall|i: int| 0 <= i < all.len() implies !(#[trigger] all[i] is Missing) by {
                if i >= k.len() {
                    assert(all[i] == items[skipped + (i - k.len())]);
                } else {
                    assert(all[i] == k[i]);
                }
            }
            lemma_all_present(all);
        } else {
            lemma_all_present(k);
            reveal(Seq::filter);
            assert((k + seq![Value::Missing]).drop_last() =~= k);
        }
    }
    assert(worth(w, both, s, Value::List(all)));
}

/// What the term of a list that has the rest of another behind it is worth.
#[verifier::spinoff_prover]
proof fn lemma_merged_worth(
    w: World,
    s: Scope,
    why: Unknown,
    old: Term,
    count: Term,
    cut: Term,
    first: Term,
    rest: Term,
    joined: Term,
    both: Term,
    alone: Term,
    r: Term,
    from: Value,
    items: Seq<Value>,
    k: Seq<Value>,
)
    requires
        why.name() == "cql:eval_target"@,
        made_call(cut, means::Function::Slice, seq![old, count]),
        made_call(joined, means::Function::ListConcat, seq![first, rest]),
        forall|x: means::Term| #[trigger]
            says_term(rest.formal(), x) ==> says_term(cut.formal(), x),
        forall|x: means::Term| #[trigger]
            says_term(both.formal(), x) ==> says_term(joined.formal(), x),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Open(o) && term_opens(
                o,
                why,
                both.formal(),
                alone.formal(),
            )),
        !(from is Missing),
        items_of_value(from) == items,
        flat_items(k),
        flat_items(items),
        worth(w, old, s, from),
        worth(w, count, s, how_many(Value::List(k))),
        worth(w, first, s, Value::List(k)),
        worth(w, alone, s, Value::List(k)),
    ensures
        worth(
            w,
            r,
            s,
            Value::List(
                if crate::told::second(w.env, "cql:eval_target"@) || k.len() > i64::MAX {
                    k
                } else {
                    merged(k, items)
                },
            ),
        ),
{
    lemma_rest_worth(w, s, old, count, cut, first, rest, joined, both, from, items, Value::List(k), k);
    let all = behind_value(k, items);
    let v = Value::List(
        if crate::told::second(w.env, "cql:eval_target"@) {
            k
        } else {
            all
        },
    );
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies crate::told::gives(
        w,
        x,
        s,
        v,
    ) by {
        let o = x->Open_0;
        let of = o.candidates->0;
        assert(says_term(both.formal(), of[0]));
        assert(says_term(alone.formal(), of[1]));
        lemma_open_term_taken(w, o, s, v);
    }
}

/// `slice` from a place that is no number is nothing.
proof fn lemma_slice_of_none(e: Env, v: Value)
    requires
        !(v is Missing),
    ensures
        comes_out(e, means::Function::Slice, seq![v, Value::Missing], Value::Missing),
{
    let args = seq![v, Value::Missing];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::Slice, args, false, inner) == Ok::<Value, Stop>(
            Value::Missing,
        ) by {
        reveal(call);
        assert(args[1] is Missing);
        assert(opentide_semantics::function::some_missing(args));
    }
}

} // verus!
#[verus_verify]
impl Lowerer<'_> {
    /// `array:filter()` of an array that is one column, where it is proved; else the flow
    /// is as it was.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            call.name@ == "array:filter"@,
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            !r ==> *final(flow) == *old(flow) && final(self).plans() == old(self).plans(),
            r ==> final(flow).told(final(self).query@, final(self).plans()) && staged(*final(flow)),
            r ==> exists|s: Stage|
                array_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout())
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "most of its lines are its proof")
    )]
    pub(super) fn filter_listed(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        let Some((name, var, to, function)) = filter_asked(call) else {
            return false;
        };
        if self.depth >= DEPTH - 1
            || !flow.cols.lists.contains(&name)
            || name != to && !flow.cols.lists.contains(&to)
            || flow.cols.taken(&var)
        {
            return false;
        }
        proof! {
            lemma_list_columns_of(flow.cols.lists.of(), name@);
            lemma_list_columns_of(flow.cols.lists.of(), to@);
        }
        proof_decl! { let ghost (place, cols) = (self.place(flow.cols), flow.cols); }
        // The arguments of the function stand one deeper than the call.
        self.depth += 1;
        let test = self.element_filter(function, &var, &flow.cols);
        self.depth -= 1;
        let Some(test) = test else {
            return false;
        };
        proof_decl! { let ghost passes = test; }
        let settled = Predicate::settle(test);
        proof_decl! { let ghost made = settled; }
        let settled = placed::put(&self.s, settled, at);
        let list = self.elements_of_column(&name, &flow.cols, at);
        proof_decl! { let ghost source = list; }
        let kept = filtered(list, var.as_str(), settled);
        proof_decl! { let ghost called = kept; }
        let kept = term(&self.s, kept, at);
        proof! {
            let depth = old(self).depth as nat;
            let (query, layout) = (self.query@, flow.cols.layout());
            assert forall|w: World, s: Scope| #[trigger] place.sees(asked(ground(w), query, layout, s.row), w, s)
                && sound(ground(w), query, layout, s.row)
                implies worth(w, kept, s, Value::List(elements_of(asked(ground(w), query, layout, s.row), name@).filter(
                    holds_for(asked(ground(w), query, layout, s.row), var@, *function, depth + 1)))) by {
                let g = ground(w);
                let q = asked(g, query, layout, s.row);
                let c = list_column(name@);
                let from = if read(q, c) is Missing { Value::List(Seq::empty()) } else { read(q, c) };
                assert(worth(w, source, s, from));
                let hold = holds_for(q, var@, *function, depth + 1);
                let items = elements_of(q, name@);
                assert(items_of_value(from) =~= items);
                lemma_column_reads(g, query, layout, s.row, name@);
                assert forall|i: int| 0 <= i < items_of_value(from).len() implies true_when(
                    w,
                    settled,
                    s.element(0, var@, #[trigger] items_of_value(from)[i]),
                    hold(items_of_value(from)[i]),
                ) by {
                    let u = items[i];
                    let here = s.element(0, var@, u);
                    assert(one_string(u));
                    assert(crate::told::alike(s, s));
                    assert(true_when(w, passes, here, passes_condition(bound(q, var@, u), *function, depth + 1)));
                    assert forall|p: means::Predicate| #[trigger] says(settled.formal(), p) implies crate::told::tells(w, p, here, hold(u)) by {
                        assert(says(made.formal(), p));
                        let of = *p->Settle_0;
                        assert(says(passes.formal(), of));
                        lemma_settle_tells(w, of, here, hold(u));
                    }
                }
                lemma_kept_worth(w, called, source, var@, settled, s, from, hold);
                assert(worth(w, called, s, Value::List(items.filter(hold))));
            }
        }
        proof_decl! { let ghost filtered_term = kept; }
        let value = if name == to {
            kept
        } else {
            self.merged_over(kept, &to, &flow.cols, at)
        };
        proof_decl! {
            let ghost (query, layout, depth) = (self.query@, flow.cols.layout(), old(self).depth as nat);
            let ghost says: spec_fn(Asked) -> Value = |q: Asked| {
                let k = elements_of(q, name@).filter(holds_for(q, var@, *function, depth + 1));
                Value::List(
                    if name@ == to@ || crate::told::second(q.env, "cql:eval_target"@) || k.len() > i64::MAX {
                        k
                    } else {
                        merged(k, elements_of(q, to@))
                    },
                )
            };
            let ghost does = filter_does(query, layout, depth, name@, var@, to@, *function, call.at);
        }
        proof! {
            assert forall|g: Ground, row: Record, new: Record|
                #![trigger list_set(row, new, to@, says(asked(g, query, layout, row))), sound(g, query, layout, row)]
                sound(g, query, layout, row) && vendors(g) && list_set(row, new, to@, says(asked(g, query, layout, row)))
                    implies sound(g, query, list_in(layout, to@), new) && exists|made: Event| #[trigger]
                    does(g, event_of(g, query, layout, row), made) && alike(
                        made,
                        event_of(g, query, list_in(layout, to@), new),
                    ) by {
                if name@ == to@ {
                    lemma_filter_gives(g, query, layout, row, new, depth, name@, var@, to@, *function, call.at);
                } else {
                    lemma_filter_into(g, query, layout, row, new, depth, name@, var@, to@, *function, call.at);
                }
            }
        }
        proof! {
            let (query, layout) = (self.query@, flow.cols.layout());
            let depth = old(self).depth as nat;
            assert forall|w: World, s: Scope| #[trigger] place.sees(asked(ground(w), query, layout, s.row), w, s)
                && sound(ground(w), query, layout, s.row)
                implies worth(w, value, s, says(asked(ground(w), query, layout, s.row))) by {
                let g = ground(w);
                let q = asked(g, query, layout, s.row);
                assert(q.env == w.env);
                let hold = holds_for(q, var@, *function, depth + 1);
                let k = elements_of(q, name@).filter(hold);
                assert(worth(w, filtered_term, s, Value::List(k)));
                if name@ != to@ {
                    lemma_column_reads(g, query, layout, s.row, name@);
                    lemma_filtered_flat(elements_of(q, name@), hold);
                }
            }
        }
        proof_with! { Ghost(says), Ghost(does) }
        self.list_node(flow, &to, value, at);
        proof! {
            let layout = cols.layout();
            let s = each_by(filter_does(self.query@, layout, self.depth as nat, name@, var@, to@, *function, call.at));
            reveal_strlit("split");
            reveal_strlit("splitString");
            reveal_strlit("array:filter");
            assert("split"@.len() != "array:filter"@.len());
            assert("splitString"@.len() != "array:filter"@.len());
            assert(array_filter_means(self.query@, layout, *call, self.depth as nat, s));
            assert(array_means(self.query@, layout, *call, self.depth as nat, s, flow.cols.layout()));
        }
        true
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// One of two terms, as a predicate holds or not.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, c: bool, a: Value, b: Value|
                #![trigger true_when(w, test, s, c), worth(w, one, s, a), worth(w, other, s, b)]
                true_when(w, test, s, c) && worth(w, one, s, a) && worth(w, other, s, b)
                    ==> worth(w, r, s, if c { a } else { b }),
    )]
    pub(super) fn filtered_or_asked(
        &self,
        test: Predicate,
        one: Term,
        other: Term,
        at: ByteSpan,
    ) -> Term {
        proof_decl! { let ghost (t, first, second) = (test, one, other); }
        let cases = vec![(test, one)];
        proof_decl! { let ghost cases_g = cases@; }
        let chosen = Term::choose(cases, Some(other));
        proof_decl! { let ghost choice = chosen; }
        let r = term(&self.s, chosen, at);
        proof! {
            assert forall|w: World, s: Scope, c: bool, a: Value, b: Value|
                #![trigger true_when(w, t, s, c), worth(w, first, s, a), worth(w, second, s, b)]
                true_when(w, t, s, c) && worth(w, first, s, a) && worth(w, second, s, b)
                    implies worth(w, r, s, if c { a } else { b }) by {
                let v = if c { a } else { b };
                assert forall|y: means::Term| #[trigger] says_term(r.formal(), y) implies crate::told::gives(w, y, s, v) by {
                    assert(says_term(choice.formal(), y));
                    let ps = y->Choose_0;
                    let last = y->Choose_1;
                    assert(cases_g.len() == 1);
                    assert(crate::made::cases_say(cases_g, ps));
                    assert(says(t.formal(), ps[0].0));
                    assert(says_term(first.formal(), ps[0].1));
                    assert(says_term(second.formal(), *last->0));
                    assert(tells(w, ps[0].0, s, c));
                    crate::told::algebra::lemma_choose_gives(w, ps, last, s, if c { 0int } else { 1int }, seq![c], v);
                }
            }
        }
        r
    }

    /// What a list column `to` that may have elements is set to, where `value` are the values
    /// written to it: those, with what the column holds past them behind them, or, where the
    /// open `eval_target` says so, those alone. Of more values than a number names, they are
    /// alone too.
    #[verus_spec(r =>
        requires
            cols.layout().lists.contains(list_column(to@)),
        ensures
            final(self).as_before(*old(self)),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            forall|w: World, s: Scope, k: Seq<Value>|
                #![trigger old(self).place(*cols).sees(asked(ground(w), old(self).query@, cols.layout(), s.row), w, s), worth(w, value, s, Value::List(k))]
                old(self).place(*cols).sees(asked(ground(w), old(self).query@, cols.layout(), s.row), w, s)
                    && sound(ground(w), old(self).query@, cols.layout(), s.row)
                    && worth(w, value, s, Value::List(k)) && flat_items(k)
                    ==> worth(
                    w,
                    r,
                    s,
                    Value::List(
                        if crate::told::second(w.env, "cql:eval_target"@) || k.len() > i64::MAX {
                            k
                        } else {
                            merged(
                                k,
                                elements_of(
                                    asked(ground(w), old(self).query@, cols.layout(), s.row),
                                    to@,
                                ),
                            )
                        },
                    ),
                ),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn merged_over(
        &mut self,
        value: Term,
        to: &str,
        cols: &crate::cql::Columns,
        at: ByteSpan,
    ) -> Term {
        proof_decl! { let ghost (place, given) = (self.place(*cols), value); }
        let old = self.elements_of_column(to, cols, at);
        proof_decl! { let ghost source = old; }
        let once = value.again();
        proof_decl! { let ghost measured = once; }
        let count = size(once);
        proof_decl! { let ghost counted = count; }
        let count = term(&self.s, count, at);
        proof_decl! { let ghost placed_count = count; }
        let args = vec![old, count];
        proof_decl! { let ghost cut_of = args@; }
        proof! {
            reveal_strlit("slice");
            reveal_strlit("list_concat");
            reveal_strlit("split");
            reveal_strlit("get");
            reveal_strlit("join");
            reveal_strlit("size");
            reveal_strlit("list");
            reveal_strlit("least");
            reveal_strlit("list_sort");
            reveal_strlit("list_distinct");
        }
        let rest = plain_call("slice", args);
        proof_decl! { let ghost cut = rest; }
        let rest = term(&self.s, rest, at);
        let same = value.again();
        proof_decl! { let ghost (first, placed_rest) = (same, rest); }
        let args = vec![same, rest];
        proof_decl! { let ghost both_of = args@; }
        let both = plain_call("list_concat", args);
        proof_decl! { let ghost joined = both; }
        let both = term(&self.s, both, at);
        let why = self.open_value("eval_target");
        let alone = value.again();
        proof_decl! { let ghost (kept_all, alone_made) = (both, alone); }
        let open = Term::open(&why, both, alone);
        proof_decl! { let ghost opened = open; }
        let r = term(&self.s, open, at);
        proof! {
            let (query, layout) = (self.query@, cols.layout());
            reveal_strlit("cql:");
            reveal_strlit("eval_target");
            reveal_strlit("cql:eval_target");
            assert("cql:"@ + "eval_target"@ =~= "cql:eval_target"@);
            assert forall|w: World, s: Scope, k: Seq<Value>|
                #![trigger place.sees(asked(ground(w), query, layout, s.row), w, s), worth(w, given, s, Value::List(k))]
                place.sees(asked(ground(w), query, layout, s.row), w, s)
                    && sound(ground(w), query, layout, s.row)
                    && worth(w, given, s, Value::List(k)) && flat_items(k)
                    implies worth(w, r, s, Value::List(if crate::told::second(w.env, "cql:eval_target"@) || k.len() > i64::MAX { k } else {
                        merged(k, elements_of(asked(ground(w), query, layout, s.row), to@))
                    })) by {
                let g = ground(w);
                let q = asked(g, query, layout, s.row);
                let c = list_column(to@);
                let from = if read(q, c) is Missing { Value::List(Seq::empty()) } else { read(q, c) };
                assert(worth(w, source, s, from));
                let items = elements_of(q, to@);
                lemma_column_reads(g, query, layout, s.row, to@);
                assert(items_of_value(from) =~= items);
                assert(worth(w, first, s, Value::List(k)));
                assert(worth(w, alone_made, s, Value::List(k)));
                assert(worth(w, measured, s, Value::List(k)));
                assert(worth(w, counted, s, how_many(Value::List(k))));
                assert(worth(w, placed_count, s, how_many(Value::List(k))));
                lemma_merged_worth(w, s, why, source, placed_count, cut, first, placed_rest, joined,
                    kept_all, alone_made, r, from, items, k);
            }
        }
        r
    }

    /// What the column of the output array is set to, of an array that is held as fields: the
    /// elements for which the function holds, or LogScale's answer where the array has more
    /// elements than are read.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH - 1,
            name@.len() > 0,
            !cols.layout().lists.contains(list_column(name@)),
            var@.len() > 0,
            over matches Some(to) ==> cols.layout().lists.contains(list_column(to@)),
            forall|other: Text| #[trigger] cols.layout().elements.contains_key(other) && other != var@
                ==> cols.layout().elements[other] != var@,
        ensures
            final(self).as_before(*old(self)),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            r matches Some(value) ==> forall|w: World, s: Scope|
                #![trigger old(self).place(*cols).sees(asked(ground(w), old(self).query@, cols.layout(), s.row), w, s)]
                old(self).place(*cols).sees(asked(ground(w), old(self).query@, cols.layout(), s.row), w, s)
                    && sound(ground(w), old(self).query@, cols.layout(), s.row) ==> worth(
                    w,
                    value,
                    s,
                    match over {
                        None => fields_kept(
                            asked(ground(w), old(self).query@, cols.layout(), s.row),
                            name@,
                            var@,
                            *function,
                            old(self).depth as nat + 1,
                            call_at,
                        ),
                        Some(to) => fields_into(
                            asked(ground(w), old(self).query@, cols.layout(), s.row),
                            name@,
                            var@,
                            *function,
                            old(self).depth as nat + 1,
                            call_at,
                            to@,
                        ),
                    },
                ),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn fields_value(
        &mut self,
        (name, var, function): (&str, &str, &Arg),
        cols: &crate::cql::Columns,
        over: Option<&str>,
        call_at: ByteSpan,
        at: ByteSpan,
    ) -> Option<Term> {
        proof_decl! { let ghost place = self.place(*cols); }
        // The arguments of the function stand one deeper than the call.
        self.depth += 1;
        let test = self.element_filter(function, var, cols);
        self.depth -= 1;
        let test = test?;
        proof_decl! { let ghost passes = test; }
        let settled = Predicate::settle(test);
        proof_decl! { let ghost made = settled; }
        let settled = placed::put(&self.s, settled, at);
        let list = self.all_elements(name, cols, at);
        proof_decl! { let ghost source = list; }
        let kept = filtered(list, var, settled);
        proof_decl! { let ghost called = kept; }
        let kept = term(&self.s, kept, at);
        proof_decl! { let ghost alone = kept; }
        let kept = match over {
            Some(to) => self.merged_over(kept, to, cols, at),
            None => kept,
        };
        let first = self.first_missing(name, cols, at);
        let past = self.whole(i64::from(ELEMENTS + 1), at);
        proof_decl! { let ghost (counted, bound_to) = (first, past); }
        let more = self.compared_whole(&first, Op::Eq(None), past, at);
        proof_decl! { let ghost test_more = more; }
        let asked_for = self.boxed_term(call_at, "array:filter", Why::Unsupported, cols);
        proof_decl! { let ghost answered = asked_for; }
        let value = self.filtered_or_asked(more, asked_for, kept, at);
        proof! {
            let depth = old(self).depth as nat;
            let (query, layout) = (self.query@, cols.layout());
            reveal(counts_first);
            reveal(compares_to);
            assert forall|w: World, s: Scope| #[trigger] place.sees(asked(ground(w), query, layout, s.row), w, s)
                && sound(ground(w), query, layout, s.row)
                implies worth(w, value, s, match over {
                    None => fields_kept(asked(ground(w), query, layout, s.row), name@, var@, *function, depth + 1, call_at),
                    Some(to) => fields_into(asked(ground(w), query, layout, s.row), name@, var@, *function, depth + 1, call_at, to@),
                }) by {
                let g = ground(w);
                let q = asked(g, query, layout, s.row);
                let o = of_asked(q);
                let n = first_from(o, name@, 0);
                lemma_first_from(o, name@, 0);
                assert(worth(w, counted, s, count_says(q, name@)));
                assert(worth(w, bound_to, s, Value::Int(17)));
                assert(compares(w, test_more, s, op_of(Op::Eq(None)), n as int, Value::Int(17)));
                let h = choose|h: bool| #[trigger]
                    true_when(w, test_more, s, h) && (Value::Int(17) is Int ==> h == int_meets(
                        op_of(Op::Eq(None)),
                        n as int,
                        Value::Int(17)->Int_0,
                    ));
                assert(true_when(w, test_more, s, n == 17));
                assert(worth(w, answered, s, unsaid_value(q, "array:filter"@, call_at)));
                let v = choose|v: Value| #[trigger] worth(w, source, s, v) && holds_elements(q, name@, v)
                    && (q.cols.lists.contains(list_column(name@)) || gap(items_of_value(v), 0) == items_of_value(v).len());
                let hold = holds_for(q, var@, *function, depth + 1);
                let items = items_of_value(v);
                assert forall|i: int| 0 <= i < items.len() implies true_when(
                    w,
                    settled,
                    s.element(0, var@, #[trigger] items[i]),
                    hold(items[i]),
                ) by {
                    let u = items[i];
                    let here = s.element(0, var@, u);
                    assert(one_string(u));
                    assert(crate::told::alike(s, s));
                    assert(true_when(w, passes, here, passes_condition(bound(q, var@, u), *function, depth + 1)));
                    assert forall|p: means::Predicate| #[trigger] says(settled.formal(), p) implies crate::told::tells(w, p, here, hold(u)) by {
                        assert(says(made.formal(), p));
                        let of = *p->Settle_0;
                        assert(says(passes.formal(), of));
                        lemma_settle_tells(w, of, here, hold(u));
                    }
                }
                lemma_kept_worth(w, called, source, var@, settled, s, v, hold);
                assert(worth(w, called, s, Value::List(items.filter(hold))));
                assert(worth(w, alone, s, Value::List(items.filter(hold))));
                if let Some(to) = over {
                    assert(q.env == w.env);
                    assert(flat_items(items)) by {
                        lemma_gap(items, 0);
                        assert forall|i: int| 0 <= i < items.len() implies !(#[trigger] items[i] is Map)
                            && !(items[i] is List) && !(items[i] is Missing) by {
                            assert(one_string(items[i]));
                        }
                    }
                    lemma_filtered_flat(items, hold);
                }
                if n <= 16 {
                    assert forall|other: Text| one_string(#[trigger] field(q, other)) by {
                        lemma_field_seen(place, q, w, s, other);
                    }
                    lemma_held_items(q, name@, v);
                }
            }
        }
        Some(value)
    }

    /// `array:filter()` of an array that is held as fields, into an output that is none of
    /// a list column, where it is proved; else the flow is as it was. Where the array has
    /// more elements than are read, the output is LogScale's.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            call.name@ == "array:filter"@,
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            !r ==> *final(flow) == *old(flow) && final(self).plans() == old(self).plans(),
            r ==> final(flow).told(final(self).query@, final(self).plans()) && staged(*final(flow)),
            r ==> exists|s: Stage|
                array_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout())
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn filter_fields(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        let Some((name, var, to, function)) = filter_asked(call) else {
            return false;
        };
        if self.depth >= DEPTH - 1
            || name.as_str().unicode_len() == 0
            || flow.cols.lists.contains(&name)
            || name != to && !flow.cols.lists.contains(&to)
            || name == to && flow.cols.lists.contains(&to)
            || flow.cols.taken(&var)
        {
            return false;
        }
        proof! {
            lemma_list_columns_of(flow.cols.lists.of(), name@);
            lemma_list_columns_of(flow.cols.lists.of(), to@);
        }
        proof_decl! { let ghost (place, cols) = (self.place(flow.cols), flow.cols); }
        let over = if name == to { None } else { Some(to.as_str()) };
        let value = self.fields_value((&name, &var, function), &flow.cols, over, call.at, at);
        let Some(value) = value else {
            return false;
        };
        proof_decl! {
            let ghost (query, layout, depth) = (self.query@, flow.cols.layout(), old(self).depth as nat);
            let ghost says: spec_fn(Asked) -> Value = |q: Asked| if name@ == to@ {
                fields_kept(q, name@, var@, *function, depth + 1, call.at)
            } else {
                fields_into(q, name@, var@, *function, depth + 1, call.at, to@)
            };
            let ghost does = filter_does(query, layout, depth, name@, var@, to@, *function, call.at);
        }
        proof! {
            assert forall|g: Ground, row: Record, new: Record|
                #![trigger list_set(row, new, to@, says(asked(g, query, layout, row))), sound(g, query, layout, row)]
                sound(g, query, layout, row) && vendors(g) && list_set(row, new, to@, says(asked(g, query, layout, row)))
                    implies sound(g, query, list_in(layout, to@), new) && exists|made: Event| #[trigger]
                    does(g, event_of(g, query, layout, row), made) && alike(
                        made,
                        event_of(g, query, list_in(layout, to@), new),
                    ) by {
                if name@ == to@ {
                    lemma_fields_gives(g, query, layout, row, new, depth, name@, var@, to@, *function, call.at);
                } else {
                    lemma_fields_into(g, query, layout, row, new, depth, name@, var@, to@, *function, call.at);
                }
            }
        }
        proof_with! { Ghost(says), Ghost(does) }
        self.list_node(flow, &to, value, at);
        proof! {
            let layout = cols.layout();
            let s = each_by(filter_does(self.query@, layout, self.depth as nat, name@, var@, to@, *function, call.at));
            reveal_strlit("split");
            reveal_strlit("splitString");
            reveal_strlit("array:filter");
            assert("split"@.len() != "array:filter"@.len());
            assert("splitString"@.len() != "array:filter"@.len());
            assert(array_filter_means(self.query@, layout, *call, self.depth as nat, s));
            assert(array_means(self.query@, layout, *call, self.depth as nat, s, flow.cols.layout()));
        }
        true
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// The `map` that sets the list column of an array: `kept` is worth what `says` does of
    /// each row, and a row that has that is what `does` asks behind the one before.
    #[verus_spec(
        with Ghost(says): Ghost<Says>, Ghost(does): Ghost<Does>
        requires
            old(flow).told(self.query@, self.plans()),
            staged(*old(flow)),
            forall|w: World, s: Scope| #[trigger] self.place(old(flow).cols).sees(asked(ground(w), self.query@, old(flow).cols.layout(), s.row), w, s)
                && sound(ground(w), self.query@, old(flow).cols.layout(), s.row)
                ==> worth(w, kept, s, says(asked(ground(w), self.query@, old(flow).cols.layout(), s.row))),
            gives_as(self.query@, old(flow).cols.layout(), to@, says, does),
        ensures
            final(flow).told(self.query@, self.plans()),
            staged(*final(flow)),
            final(flow).cols.layout() == list_in(old(flow).cols.layout(), to@),
            final(flow).may() == behind(old(flow).may(), each_by(does)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "most of its lines are its proof")
    )]
    pub(super) fn list_node(
        &self,
        flow: &mut Flow,
        to: &str,
        kept: crate::form::Term,
        at: ByteSpan,
    ) {
        proof_decl! {
            let ghost (names, cols) = (self.plans(), flow.cols.layout());
            let ghost query = self.query@;
            let ghost (was, start) = (flow.may(), *flow);
            let ghost s = start.shape(query);
        }
        flow.cols.set_list(to);
        let column = listed(to);
        proof_decl! { let ghost of = seq![(column, kept)]; }
        let set = vec![(column, kept)];
        proof! { assert(set@ =~= of); }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost under = input.formal(); }
        let node = input.map(set);
        flow.plan = self.plan_placed(node, at);
        proof! {
            let c = list_column(to@);
            let t = flow.shape(query);
            let values: spec_fn(Asked) -> Seq<Value> = |q: Asked| seq![says(q)];
            let none = Seq::<Text>::empty();
            assert(all_own(start.cols.kept().1));
            assert(t.cols == list_in(s.cols, to@));
            assert forall|p: means::Plan| #[trigger] says_plan(node.formal(), p) implies says_map(p, under, of, None, none) by {
                lemma_sets(node.formal(), under, of, p);
            }
            assert forall|k: int| 0 <= k < of.len() implies worth_there(
                names,
                s.query,
                s.cols,
                (#[trigger] of[k]).1,
                nth_of(values, k),
            ) by {
                assert(k == 0);
                assert forall|w: World, here: Scope|
                    has_plans(w, names) && #[trigger] sound(ground(w), s.query, s.cols, here.row)
                        implies #[trigger] worth(w, of[k].1, here, nth_of(values, k)(asked(ground(w), s.query, s.cols, here.row))) by {
                    let q = asked(ground(w), s.query, s.cols, here.row);
                    assert(q.env == w.env);
                    assert((Place { query, cols }).sees(q, w, here));
                    assert(worth(w, kept, here, says(q)));
                }
            }
            lemma_column_of_the_name(to@);
            lemma_by_keys(start.cols.kept().1, false);
            let keys = columns(start.cols.kept().1);
            assert(!keys.contains(c)) by {
                if keys.contains(c) {
                    let i = choose|i: int| 0 <= i < keys.len() && keys[i] == c;
                    assert(own(start.cols.kept().1[i].0));
                }
            }
            assert(does_as(s, t, of, None, none, names, values, does)) by {
                assert forall|w: World, row: Record, new: Record|
                    #![trigger has_plans(w, names), fit(ground(w), s, row), fit(ground(w), t, new)]
                    has_plans(w, names) && fit(ground(w), s, row) && is_behind(
                        row,
                        new,
                        of,
                        values(asked(ground(w), s.query, s.cols, row)),
                        None,
                        none,
                    ) implies fit(ground(w), t, new) && changes(
                        ground(w),
                        does,
                        event_of(ground(w), s.query, s.cols, row),
                        event_of(ground(w), t.query, t.cols, new),
                    ) by {
                    let g = ground(w);
                    let q = asked(g, query, cols, row);
                    super::super::super::lemma_plans_vendors(*self);
                    assert((names.given)(g));
                    assert(vendors(g));
                    assert(admits(w.module, w.env) && ground(w) == g);
                    assert(a_run(g));
                    assert((s.also)(g, row));
                    assert(sound(g, query, cols, row));
                    lemma_one_column(row, new, of, to@, says(q));
                    assert(sound(g, query, list_in(cols, to@), new));
                    assert(all_there(start.cols.kept().0, row));
                    assert forall|n: Text| #[trigger] flow.cols.kept().0.contains(n) implies !(value_at(new, column_of(n)) is Missing) by {
                        assert(start.cols.kept().0.contains(n) && n != to@ + seq!['[', ']']);
                        lemma_columns_apart(n, to@ + seq!['[', ']']);
                    }
                    assert(all_there(flow.cols.kept().0, new));
                }
                assert forall|w: World, a: Record, b: Record, x: Record, y: Record|
                    #![trigger has_plans(w, names), (t.by)(ground(w), x, y), (s.by)(ground(w), a, b)]
                    {
                        &&& has_plans(w, names)
                        &&& fit(ground(w), s, a)
                        &&& fit(ground(w), s, b)
                        &&& is_behind(a, x, of, values(asked(ground(w), s.query, s.cols, a)), None, none)
                        &&& is_behind(b, y, of, values(asked(ground(w), s.query, s.cols, b)), None, none)
                    } implies (t.by)(ground(w), x, y) == (s.by)(ground(w), a, b) by {
                    lemma_one_column(a, x, of, to@, says(asked(ground(w), s.query, s.cols, a)));
                    lemma_one_column(b, y, of, to@, says(asked(ground(w), s.query, s.cols, b)));
                    assert forall|k: Text| #[trigger] keys.contains(k) implies value_at(x, k) == value_at(a, k)
                        && value_at(y, k) == value_at(b, k) by {}
                }
            }
            lemma_mapped(node.formal(), under, of, None, none, names, s, t, was, values, does);
            lemma_behind_closed(was, each_by(does));
            flow.said@ = behind(was, each_by(does));
            lemma_as_flows(flow.plan.formal(), node.formal(), names, t, behind(was, each_by(does)));
        }
    }
}

verus! {

/// Whether some run of some module has this ground.
pub(super) open spec fn a_run(g: Ground) -> bool {
    exists|w: World| admits(w.module, w.env) && #[trigger] ground(w) == g
}

/// Whether a row that has what `says` does in the list column of `to` is one of the flow
/// behind, and what `does` asks behind the one before.
pub(super) open spec fn gives_as(
    query: Text,
    cols: Layout,
    to: Text,
    says: spec_fn(Asked) -> Value,
    does: spec_fn(Ground, Event, Event) -> bool,
) -> bool {
    forall|g: Ground, row: Record, new: Record|
        #![trigger list_set(row, new, to, says(asked(g, query, cols, row))), sound(g, query, cols, row)]
        sound(g, query, cols, row) && vendors(g) && a_run(g) && list_set(
            row,
            new,
            to,
            says(asked(g, query, cols, row)),
        ) ==> sound(g, query, list_in(cols, to), new) && exists|made: Event| #[trigger]
            does(g, event_of(g, query, cols, row), made) && alike(
                made,
                event_of(g, query, list_in(cols, to), new),
            )
}

} // verus!
