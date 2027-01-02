//! `array:eval()` of an array that is one column or held as fields: a `map` sets the list
//! column of the output array to the values of the assignment for the elements that pass
//! the tests of the function. The result overwrites the array. Where an array held as
//! fields has more elements than are read, the output is LogScale's.

#[cfg(verus_keep_ghost)]
use super::super::super::elements::lemma_gap;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::merged::{lemma_into_list, merged};
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::arg_written;
use opentide_cql::reading::{Assignment, Call, Expr, Given, Kind, Stage as Written, Step};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Site};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{get, present};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed as items_of_value};
use vstd::prelude::*;

use super::super::super::elements::{ELEMENTS, flat};
use super::super::super::names::bare;
use super::super::super::steps::written::{each_once, given, text_written};
use super::super::super::{Columns, DEPTH, Flow, Lowerer};
use crate::called::{filtered, mapped};
#[cfg(verus_keep_ghost)]
use crate::called::{kept_of, lemma_kept_worth, lemma_mapped_worth, over_each};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Op, Predicate, Term, Why};
use crate::placed::{self, term};
#[cfg(verus_keep_ghost)]
use crate::told::either::lemma_first_there;

#[cfg(verus_keep_ghost)]
use super::super::super::elements::{gap, holds_elements};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::Stage;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::appended_nodes::{first_from, lemma_first_from};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::appended_stage::{count_says, of_asked};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::split_nodes::lemma_digits_decimal;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::split_written::{
    holds_parts, lemma_parts_set, lemma_still_sound, list_set,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::{lemma_lists, list_in};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{
    alike, asked, behind, each_by, event_of, flat as flat_value, is_row, sound, vendors,
};
#[cfg(verus_keep_ghost)]
use super::super::super::lemma_list_columns_of;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{
    Asked, Layout, bound, field, list_column, read, unsaid_value, value,
};
#[cfg(verus_keep_ghost)]
use super::super::super::seen::{Place, lemma_field_seen, one_string};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::arrays::{
    array_eval_means, array_in, array_means, but_for_the_name, eval_args, eval_body, eval_does,
    eval_element, longer_than_read, plain_test, unnumbered,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::parsed::row_asked;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::rows::{self, evaluated, written};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Event, nth, set, there};
#[cfg(verus_keep_ghost)]
use super::super::staged;
#[cfg(verus_keep_ghost)]
use super::append_fields::{compares, compares_to, counts_first, int_meets, op_of};
use super::array_filter::writes_none;
#[cfg(verus_keep_ghost)]
use super::array_filter::{
    a_run, elements_of, flat_items, held_items, lemma_asked_written, lemma_column_reads,
    lemma_held_items, lemma_longer, lemma_reads_column,
};
#[cfg(verus_keep_ghost)]
use crate::made::{says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_all};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_settle_tells, true_when, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

verus! {

/// The values of the array that the meaning reads of a row.
spec fn eval_items(q: Asked, array: Text) -> Seq<Value> {
    if q.cols.lists.contains(list_column(array)) {
        elements_of(q, array)
    } else {
        held_items(q, array)
    }
}

/// Whether an element passes every test of the function.
spec fn passes(q: Asked, var: Text, tests: Seq<Step>, depth: nat) -> spec_fn(Value) -> bool {
    |u: Value|
        forall|j: int|
            0 <= j < tests.len() ==> super::super::super::meaning::step_holds(
                bound(q, var, u),
                #[trigger] tests[j],
                depth,
            )
}

/// What the function writes for an element that passes: the value of the assignment, and in
/// place the element where that has none.
spec fn made_of(q: Asked, var: Text, to: Text, expr: Expr, depth: nat) -> spec_fn(Value) -> Value {
    |u: Value|
        {
            let v = value(bound(q, var, u), expr, depth);
            if var == to && v is Missing {
                u
            } else {
                v
            }
        }
}

/// What the list column of the output array holds.
spec fn evals(
    q: Asked,
    array: Text,
    var: Text,
    to: Text,
    tests: Seq<Step>,
    expr: Expr,
    depth: nat,
    at: ByteSpan,
) -> Value {
    if !q.cols.lists.contains(list_column(array)) && first_from(of_asked(q), array, 0) == 17 {
        unsaid_value(q, "array:eval"@, at)
    } else {
        Value::List(
            present(
                eval_items(q, array).filter(passes(q, var, tests, depth)).map_values(
                    made_of(q, var, to, expr, depth),
                ),
            ),
        )
    }
}

/// The same into another list column, where what that holds past the written ones may
/// stay.
spec fn evals_into(
    q: Asked,
    array: Text,
    var: Text,
    to: Text,
    tests: Seq<Step>,
    expr: Expr,
    depth: nat,
    at: ByteSpan,
) -> Value {
    if !q.cols.lists.contains(list_column(array)) && first_from(of_asked(q), array, 0) == 17 {
        unsaid_value(q, "array:eval"@, at)
    } else {
        let k = items_of_value(evals(q, array, var, to, tests, expr, depth, at));
        Value::List(
            if crate::told::second(q.env, "cql:eval_target"@) || k.len() > i64::MAX {
                k
            } else {
                merged(k, elements_of(q, to))
            },
        )
    }
}

/// What a term that may be merged into a list column says of the values written.
spec fn told_into(into: bool, q: Asked, to: Text, out: Value) -> Value {
    if into {
        let k = items_of_value(out);
        Value::List(
            if crate::told::second(q.env, "cql:eval_target"@) || k.len() > i64::MAX {
                k
            } else {
                merged(k, elements_of(q, to))
            },
        )
    } else {
        out
    }
}

/// Whether what the function writes for each element is one string.
spec fn one_strings_made(
    q: Asked,
    array: Text,
    var: Text,
    to: Text,
    expr: Expr,
    depth: nat,
) -> bool {
    forall|u: Value| one_string(u) ==> one_string(#[trigger] made_of(q, var, to, expr, depth)(u))
}

proof fn lemma_present_has(of: Seq<Value>)
    ensures
        present(of) == of.filter(|v: Value| there(v)),
{
    assert((|v: Value| !(v is Missing)) =~= (|v: Value| there(v)));
}

/// The values that are there of those made of the ones that pass are those of the meaning.
proof fn lemma_passed_made(
    items: Seq<Value>,
    hold: spec_fn(Value) -> bool,
    make: spec_fn(Value) -> Value,
    each: spec_fn(Value) -> Value,
)
    requires
        forall|i: int|
            0 <= i < items.len() ==> #[trigger] each(items[i]) == if hold(items[i]) {
                make(items[i])
            } else {
                Value::Missing
            },
    ensures
        items.filter(hold).map_values(make).filter(|v: Value| there(v)) == items.map_values(
            each,
        ).filter(|v: Value| there(v)),
    decreases items.len(),
{
    reveal(Seq::filter);
    let keep = |v: Value| there(v);
    if items.len() > 0 {
        let rest = items.drop_last();
        let last = items.last();
        assert forall|i: int| 0 <= i < rest.len() implies #[trigger] each(rest[i]) == if hold(
            rest[i],
        ) {
            make(rest[i])
        } else {
            Value::Missing
        } by {
            assert(rest[i] == items[i]);
        }
        lemma_passed_made(rest, hold, make, each);
        assert(items.map_values(each).drop_last() =~= rest.map_values(each));
        assert(items.map_values(each).last() == each(last));
        assert(each(last) == each(items[items.len() - 1]));
        if hold(last) {
            let kept = rest.filter(hold).push(last);
            assert(items.filter(hold) == kept);
            assert(kept.map_values(make).drop_last() =~= rest.filter(hold).map_values(make));
            assert(kept.map_values(make).last() == make(last));
        } else {
            assert(items.filter(hold) == rest.filter(hold));
        }
    }
}

/// What the meaning says the function writes for one element.
proof fn lemma_evaluated(
    q: Asked,
    x: Event,
    var: Text,
    to: Text,
    tests: Seq<Step>,
    assignment: Assignment,
    depth: nat,
    u: Value,
)
    requires
        one_string(u),
        one_strings_made(q, x_array(), var, to, *assignment.value, depth + 1),
    ensures
        evaluated(x, var, eval_element(q, depth, var, to, tests, assignment), to, u) == if passes(
            q,
            var,
            tests,
            depth + 1,
        )(u) {
            made_of(q, var, to, *assignment.value, depth + 1)(u)
        } else {
            Value::Missing
        },
{
    let e = set(set(x, to, Value::Missing), var, u);
    assert(e(var) == u);
    let at = bound(q, var, u);
    let v = value(at, *assignment.value, depth + 1);
    assert(one_string(made_of(q, var, to, *assignment.value, depth + 1)(u)));
    assert(e(to) == if to == var {
        u
    } else {
        Value::Missing
    });
}

spec fn x_array() -> Text {
    Seq::empty()
}

/// A row with the values that the function writes is what the meaning asks behind the one
/// before, where the array is read whole.
#[verifier::spinoff_prover]
proof fn lemma_values_written(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    depth: nat,
    array: Text,
    var: Text,
    to: Text,
    tests: Seq<Step>,
    assignment: Assignment,
    at: ByteSpan,
    items: Seq<Value>,
)
    requires
        sound(g, query, cols, row),
        to == array,
        rows::reads(event_of(g, query, cols, row), array, items),
        items.len() <= i64::MAX,
        flat_items(items),
        one_strings_made(
            asked(g, query, cols, row),
            x_array(),
            var,
            to,
            *assignment.value,
            depth + 1,
        ),
        !longer_than_read(cols, event_of(g, query, cols, row), array, to),
        list_set(
            row,
            new,
            to,
            Value::List(
                present(
                    items.filter(
                        passes(asked(g, query, cols, row), var, tests, depth + 1),
                    ).map_values(
                        made_of(asked(g, query, cols, row), var, to, *assignment.value, depth + 1),
                    ),
                ),
            ),
        ),
    ensures
        sound(g, query, list_in(cols, to), new),
        exists|made: Event| #[trigger]
            eval_does(query, cols, depth, array, var, to, tests, assignment, at)(
                g,
                event_of(g, query, cols, row),
                made,
            ) && alike(made, event_of(g, query, list_in(cols, to), new)),
{
    let q = asked(g, query, cols, row);
    let x = event_of(g, query, cols, row);
    let y = event_of(g, query, list_in(cols, to), new);
    let hold = passes(q, var, tests, depth + 1);
    let make = made_of(q, var, to, *assignment.value, depth + 1);
    let body = eval_element(q, depth, var, to, tests, assignment);
    let each = |u: Value| evaluated(x, var, body, to, u);
    let kept = items.filter(hold);
    let all = kept.map_values(make);
    let out = present(all);
    let v = Value::List(out);
    assert forall|i: int| 0 <= i < items.len() implies #[trigger] each(items[i]) == if hold(
        items[i],
    ) {
        make(items[i])
    } else {
        Value::Missing
    } by {
        let u = items[i];
        assert(one_string(u));
        lemma_evaluated(q, x, var, to, tests, assignment, depth, u);
    }
    lemma_passed_made(items, hold, make, each);
    lemma_present_has(all);
    let keep = |v: Value| there(v);
    assert(out == items.map_values(each).filter(keep));
    items.lemma_filter_len(hold);
    all.lemma_filter_len(keep);
    assert forall|i: int| 0 <= i < out.len() implies !(#[trigger] out[i] is Map) && !(
    out[i] is List) && !(out[i] is Missing) by {
        assert(all.filter(keep).contains(out[i]));
        all.lemma_filter_contains_rev(keep, out[i]);
        all.lemma_filter_pred(keep, i);
        let k = choose|k: int| 0 <= k < all.len() && all[k] == out[i];
        let u = kept[k];
        assert(kept.contains(u));
        items.lemma_filter_contains_rev(hold, u);
        assert(one_string(u));
        assert(one_string(make(u)));
    }
    assert(flat_value(v));
    assert(holds_parts(v, out));
    lemma_parts_set(g, query, cols, row, new, to, v, out);
    let parted = |name: Text|
        if name.len() == 0 {
            x(name)
        } else {
            y(name)
        };
    // The parts are written from the start with nothing past them.
    let wrote = written(x, to, 0, out, false);
    assert(but_for_the_name(wrote, parted, to)) by {
        assert forall|name: Text| name != to + seq!['[', ']'] implies #[trigger] parted(name)
            == wrote(name) by {
            if name.len() == 0 {
                assert forall|i: nat| name != #[trigger] nth(to, i) by {
                    lemma_digits_decimal(i);
                }
            }
        }
    }
    assert(rows::array_eval(rows_asked(g), x, array, var, body, to, wrote)) by {
        assert(!rows::stays(rows_asked(g), array, to));
        assert(rows::reads(x, array, items));
    }
    assert(is_row(g, q, x) && row_asked(g, query, cols, x, q));
    assert(eval_does(query, cols, depth, array, var, to, tests, assignment, at)(g, x, parted));
}

/// [`lemma_out_flat`] of elements of which none is missing.
proof fn lemma_out_of_items(
    q: Asked,
    var: Text,
    to: Text,
    tests: Seq<Step>,
    expr: Expr,
    depth: nat,
    items: Seq<Value>,
)
    requires
        forall|i: int|
            0 <= i < items.len() ==> one_string(#[trigger] items[i]) && !(items[i] is Missing),
        one_strings_made(q, x_array(), var, to, expr, depth),
    ensures
        flat_items(
            present(
                items.filter(passes(q, var, tests, depth)).map_values(
                    made_of(q, var, to, expr, depth),
                ),
            ),
        ),
{
    assert(flat_items(items)) by {
        assert forall|i: int| 0 <= i < items.len() implies !(#[trigger] items[i] is Map) && !(
        items[i] is List) && !(items[i] is Missing) by {
            assert(one_string(items[i]));
        }
    }
    lemma_out_flat(q, var, to, tests, expr, depth, items);
}

/// What the function writes of values that a field holds are such values.
proof fn lemma_out_flat(
    q: Asked,
    var: Text,
    to: Text,
    tests: Seq<Step>,
    expr: Expr,
    depth: nat,
    items: Seq<Value>,
)
    requires
        flat_items(items),
        one_strings_made(q, x_array(), var, to, expr, depth),
    ensures
        ({
            let out = present(
                items.filter(passes(q, var, tests, depth)).map_values(
                    made_of(q, var, to, expr, depth),
                ),
            );
            flat_items(out) && out.len() <= items.len() && out == items.filter(
                passes(q, var, tests, depth),
            ).map_values(made_of(q, var, to, expr, depth)).filter(|v: Value| there(v))
        }),
{
    let hold = passes(q, var, tests, depth);
    let make = made_of(q, var, to, expr, depth);
    let kept = items.filter(hold);
    let all = kept.map_values(make);
    let out = present(all);
    lemma_present_has(all);
    let keep = |v: Value| there(v);
    items.lemma_filter_len(hold);
    all.lemma_filter_len(keep);
    assert forall|i: int| 0 <= i < out.len() implies !(#[trigger] out[i] is Map) && !(
    out[i] is List) && !(out[i] is Missing) by {
        assert(all.filter(keep).contains(out[i]));
        all.lemma_filter_contains_rev(keep, out[i]);
        all.lemma_filter_pred(keep, i);
        let k = choose|k: int| 0 <= k < all.len() && all[k] == out[i];
        let u = kept[k];
        assert(kept.contains(u));
        items.lemma_filter_contains_rev(hold, u);
        assert(one_string(u));
        assert(one_string(make(u)));
    }
}

/// An array that is held as fields, evaluated into another list column.
#[verifier::spinoff_prover]
proof fn lemma_eval_fields_into(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    depth: nat,
    array: Text,
    var: Text,
    to: Text,
    tests: Seq<Step>,
    assignment: Assignment,
    at: ByteSpan,
)
    requires
        sound(g, query, cols, row),
        to != array,
        vendors(g),
        array.len() > 0,
        !cols.lists.contains(list_column(array)),
        cols.lists.contains(list_column(to)),
        one_strings_made(
            asked(g, query, cols, row),
            x_array(),
            var,
            to,
            *assignment.value,
            depth + 1,
        ),
        list_set(
            row,
            new,
            to,
            evals_into(
                asked(g, query, cols, row),
                array,
                var,
                to,
                tests,
                *assignment.value,
                depth + 1,
                at,
            ),
        ),
    ensures
        sound(g, query, list_in(cols, to), new),
        exists|made: Event| #[trigger]
            eval_does(query, cols, depth, array, var, to, tests, assignment, at)(
                g,
                event_of(g, query, cols, row),
                made,
            ) && alike(made, event_of(g, query, list_in(cols, to), new)),
{
    let q = asked(g, query, cols, row);
    let x = event_of(g, query, cols, row);
    let y = event_of(g, query, list_in(cols, to), new);
    assert(is_row(g, q, x) && row_asked(g, query, cols, x, q));
    let does = eval_does(query, cols, depth, array, var, to, tests, assignment, at);
    let o = of_asked(q);
    let n = first_from(o, array, 0);
    lemma_first_from(o, array, 0);
    lemma_longer(g, query, cols, row, array, array);
    if n == 17 {
        let v = unsaid_value(q, "array:eval"@, at);
        reveal_with_fuel(opentide_semantics::value::one, 3);
        assert(!(v is List) && !(v is Map));
        lemma_asked_written(g, query, cols, row, new, to, v);
        let made = choose|made: Event| #[trigger]
            super::super::super::stages::arrays::filtered_as_a_whole(x, made, to, v) && alike(
                made,
                y,
            );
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
        assert(flat_items(items));
        assert(eval_items(q, array) == items);
        let hold = passes(q, var, tests, depth + 1);
        let make = made_of(q, var, to, *assignment.value, depth + 1);
        lemma_out_flat(q, var, to, tests, *assignment.value, depth + 1, items);
        let out = present(items.filter(hold).map_values(make));
        assert(items_of_value(evals(q, array, var, to, tests, *assignment.value, depth + 1, at))
            == out);
        lemma_column_reads(g, query, cols, row, to);
        let stays = rows::stays(rows_asked(g), array, to);
        assert(stays == !crate::told::second(q.env, "cql:eval_target"@));
        assert(out.len() <= i64::MAX);
        if stays && unnumbered(x, to) {
            let old = elements_of(q, to);
            let all = merged(out, old);
            assert(flat_items(all)) by {
                assert forall|i: int| 0 <= i < all.len() implies !(#[trigger] all[i] is Map) && !(
                all[i] is List) && !(all[i] is Missing) by {
                    if i >= out.len() {
                        assert(all[i] == old[old.len() - (all.len() - i)]);
                    } else {
                        assert(all[i] == out[i]);
                    }
                }
            }
            assert(flat_value(Value::List(all)));
            lemma_still_sound(g, query, cols, row, new, to, Value::List(all));
            assert(does(g, x, y));
        } else {
            lemma_into_list(g, query, cols, row, new, to, out, stays);
            let body = eval_element(q, depth, var, to, tests, assignment);
            let each = |u: Value| evaluated(x, var, body, to, u);
            assert forall|i: int| 0 <= i < items.len() implies #[trigger] each(items[i]) == if hold(
                items[i],
            ) {
                make(items[i])
            } else {
                Value::Missing
            } by {
                let u = items[i];
                assert(one_string(u));
                lemma_evaluated(q, x, var, to, tests, assignment, depth, u);
            }
            lemma_passed_made(items, hold, make, each);
            let keep = |v: Value| there(v);
            assert(out == items.map_values(each).filter(keep));
            let wrote = written(x, to, 0, out, stays);
            let parted = choose|made: Event| #[trigger]
                but_for_the_name(wrote, made, to) && alike(made, y);
            assert(rows::array_eval(rows_asked(g), x, array, var, body, to, wrote)) by {
                assert(rows::reads(x, array, items));
            }
            assert(but_for_the_name(wrote, parted, to));
            assert(does(g, x, parted));
        }
    }
}

/// The same into another list column, where what it holds past the written ones may stay.
#[verifier::spinoff_prover]
proof fn lemma_eval_into(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    depth: nat,
    array: Text,
    var: Text,
    to: Text,
    tests: Seq<Step>,
    assignment: Assignment,
    at: ByteSpan,
)
    requires
        sound(g, query, cols, row),
        to != array,
        vendors(g),
        cols.lists.contains(list_column(array)),
        cols.lists.contains(list_column(to)),
        one_strings_made(
            asked(g, query, cols, row),
            x_array(),
            var,
            to,
            *assignment.value,
            depth + 1,
        ),
        list_set(
            row,
            new,
            to,
            Value::List(
                {
                    let q = asked(g, query, cols, row);
                    let k = items_of_value(
                        evals(q, array, var, to, tests, *assignment.value, depth + 1, at),
                    );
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
            eval_does(query, cols, depth, array, var, to, tests, assignment, at)(
                g,
                event_of(g, query, cols, row),
                made,
            ) && alike(made, event_of(g, query, list_in(cols, to), new)),
{
    let q = asked(g, query, cols, row);
    let x = event_of(g, query, cols, row);
    let y = event_of(g, query, list_in(cols, to), new);
    assert(is_row(g, q, x) && row_asked(g, query, cols, x, q));
    let items = elements_of(q, array);
    lemma_column_reads(g, query, cols, row, array);
    lemma_column_reads(g, query, cols, row, to);
    assert(eval_items(q, array) == items);
    let hold = passes(q, var, tests, depth + 1);
    let make = made_of(q, var, to, *assignment.value, depth + 1);
    lemma_out_flat(q, var, to, tests, *assignment.value, depth + 1, items);
    let out = present(items.filter(hold).map_values(make));
    assert(items_of_value(evals(q, array, var, to, tests, *assignment.value, depth + 1, at))
        == out);
    let stays = rows::stays(rows_asked(g), array, to);
    assert(stays == !crate::told::second(q.env, "cql:eval_target"@));
    let does = eval_does(query, cols, depth, array, var, to, tests, assignment, at);
    if unnumbered(x, array) || stays && unnumbered(x, to) {
        let old = elements_of(q, to);
        let all = if stays && out.len() <= i64::MAX {
            merged(out, old)
        } else {
            out
        };
        assert(flat_items(all)) by {
            assert forall|i: int| 0 <= i < all.len() implies !(#[trigger] all[i] is Map) && !(
            all[i] is List) && !(all[i] is Missing) by {
                if i >= out.len() {
                    assert(all[i] == old[old.len() - (all.len() - i)]);
                } else {
                    assert(all[i] == out[i]);
                }
            }
        }
        assert(flat_value(Value::List(all)));
        lemma_still_sound(g, query, cols, row, new, to, Value::List(all));
        assert(does(g, x, y));
    } else {
        lemma_reads_column(g, query, cols, row, array);
        assert(out.len() <= i64::MAX);
        lemma_into_list(g, query, cols, row, new, to, out, stays);
        let body = eval_element(q, depth, var, to, tests, assignment);
        let each = |u: Value| evaluated(x, var, body, to, u);
        assert forall|i: int| 0 <= i < items.len() implies #[trigger] each(items[i]) == if hold(
            items[i],
        ) {
            make(items[i])
        } else {
            Value::Missing
        } by {
            let u = items[i];
            assert(one_string(u));
            lemma_evaluated(q, x, var, to, tests, assignment, depth, u);
        }
        lemma_passed_made(items, hold, make, each);
        let keep = |v: Value| there(v);
        assert(out == items.map_values(each).filter(keep));
        let wrote = written(x, to, 0, out, stays);
        let parted = choose|made: Event| #[trigger]
            but_for_the_name(wrote, made, to) && alike(made, y);
        assert(rows::array_eval(rows_asked(g), x, array, var, body, to, wrote)) by {
            assert(rows::reads(x, array, items));
        }
        assert(but_for_the_name(wrote, parted, to));
        assert(does(g, x, parted));
    }
}

/// The event of such a row is what the meaning asks behind the one before.
proof fn lemma_eval_gives(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    depth: nat,
    array: Text,
    var: Text,
    to: Text,
    tests: Seq<Step>,
    assignment: Assignment,
    at: ByteSpan,
)
    requires
        sound(g, query, cols, row),
        to == array,
        vendors(g),
        array.len() > 0,
        cols.lists.contains(list_column(array)) || !cols.lists.contains(list_column(to)),
        one_strings_made(
            asked(g, query, cols, row),
            x_array(),
            var,
            to,
            *assignment.value,
            depth + 1,
        ),
        list_set(
            row,
            new,
            to,
            evals(
                asked(g, query, cols, row),
                array,
                var,
                to,
                tests,
                *assignment.value,
                depth + 1,
                at,
            ),
        ),
    ensures
        sound(g, query, list_in(cols, to), new),
        exists|made: Event| #[trigger]
            eval_does(query, cols, depth, array, var, to, tests, assignment, at)(
                g,
                event_of(g, query, cols, row),
                made,
            ) && alike(made, event_of(g, query, list_in(cols, to), new)),
{
    let q = asked(g, query, cols, row);
    let x = event_of(g, query, cols, row);
    let y = event_of(g, query, list_in(cols, to), new);
    assert(is_row(g, q, x) && row_asked(g, query, cols, x, q));
    let does = eval_does(query, cols, depth, array, var, to, tests, assignment, at);
    let o = of_asked(q);
    let n = first_from(o, array, 0);
    lemma_first_from(o, array, 0);
    if cols.lists.contains(list_column(array)) {
        let items = elements_of(q, array);
        lemma_column_reads(g, query, cols, row, array);
        if unnumbered(x, array) {
            let hold = passes(q, var, tests, depth + 1);
            let make = made_of(q, var, to, *assignment.value, depth + 1);
            let kept = items.filter(hold);
            let all = kept.map_values(make);
            let out = present(all);
            lemma_present_has(all);
            let keep = |v: Value| there(v);
            assert forall|i: int| 0 <= i < out.len() implies !(#[trigger] out[i] is Map) && !(
            out[i] is List) && !(out[i] is Missing) by {
                assert(all.filter(keep).contains(out[i]));
                all.lemma_filter_contains_rev(keep, out[i]);
                all.lemma_filter_pred(keep, i);
                let k = choose|k: int| 0 <= k < all.len() && all[k] == out[i];
                let u = kept[k];
                assert(kept.contains(u));
                items.lemma_filter_contains_rev(hold, u);
                assert(one_string(u));
                assert(one_string(make(u)));
            }
            assert(flat_value(Value::List(out)));
            lemma_still_sound(g, query, cols, row, new, to, Value::List(out));
            assert(does(g, x, y));
        } else {
            lemma_reads_column(g, query, cols, row, array);
            lemma_values_written(
                g,
                query,
                cols,
                row,
                new,
                depth,
                array,
                var,
                to,
                tests,
                assignment,
                at,
                items,
            );
        }
    } else {
        lemma_longer(g, query, cols, row, array, to);
        if n == 17 {
            let v = unsaid_value(q, "array:eval"@, at);
            reveal_with_fuel(opentide_semantics::value::one, 3);
            assert(!(v is List) && !(v is Map));
            lemma_asked_written(g, query, cols, row, new, to, v);
            let made = choose|made: Event| #[trigger]
                super::super::super::stages::arrays::filtered_as_a_whole(x, made, to, v) && alike(
                    made,
                    y,
                );
            assert(does(g, x, made));
        } else {
            let items = held_items(q, array);
            assert forall|i: nat| i <= 16 implies x(#[trigger] nth(array, i)) == field(
                q,
                nth(array, i),
            ) by {
                lemma_digits_decimal(i);
            }
            assert forall|i: int| 0 <= i < items.len() implies there(#[trigger] items[i])
                && items[i] == x(nth(array, i as nat)) && !(items[i] is Map) && !(
            items[i] is List) by {
                assert(there(o(nth(array, i as nat))));
                lemma_digits_decimal(i as nat);
                assert(cols.elements == Map::<Text, Text>::empty());
                super::super::super::columns::lemma_field_one_string(q, nth(array, i as nat));
            }
            assert(!there(x(nth(array, items.len())))) by {
                assert(!there(o(nth(array, n))));
            }
            assert(rows::reads(x, array, items));
            lemma_values_written(
                g,
                query,
                cols,
                row,
                new,
                depth,
                array,
                var,
                to,
                tests,
                assignment,
                at,
                items,
            );
        }
    }
}

} // verus!

/// The array of an `array:eval()`, the variable of its function, the array that it writes,
/// the stages of the function, how many of them filter and the assignment at their end.
type EvalAsked<'a> = (String, String, String, &'a [Step], usize, &'a Assignment);

/// The array, the name of an element, the output array, the stages of the function, how many
/// of them are tests and the value of its assignment, of a call of this form.
#[verus_spec(r =>
    ensures
        r matches Some((array, var, to, steps, count, assignment)) ==> eval_args(*call) == Some(
            (array@, var@, to@, steps@.take(count as int), *assignment),
        ) && var@.len() > 0 && count < steps@.len(),
)]
fn eval_asked(call: &Call) -> Option<EvalAsked<'_>> {
    let parameters = ["array", "asArray", "function", "var"];
    if call.stray || !each_once(call, &parameters) {
        return None;
    }
    let array = given(call, "array")?;
    let name = flat(text_written(array)?.as_str())?;
    let function = given(call, "function")?;
    let Given::Expr(expr) = &function.is else {
        return None;
    };
    let Kind::Subquery(Some(pipeline)) = &expr.is else {
        return None;
    };
    let steps = pipeline.steps.as_slice();
    let n = steps.len();
    if n == 0 {
        return None;
    }
    let var = match given(call, "var") {
        Some(other) => {
            let var = bare(text_written(other)?.as_str());
            if var.as_str().unicode_len() == 0 {
                return None;
            }
            var
        }
        None => name.clone(),
    };
    if name.as_str().unicode_len() == 0 {
        return None;
    }
    let to = match given(call, "asArray") {
        Some(other) => flat(text_written(other)?.as_str())?,
        None => name.clone(),
    };
    let Written::Assign(assignment) = &steps[n - 1].is else {
        return None;
    };
    if bare(text_written(&assignment.field)?.as_str()).as_str() != to.as_str() {
        return None;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == steps@.len(),
            n > 0,
            i <= n - 1,
            forall|k: int| 0 <= k < i ==> plain_test(#[trigger] steps@[k]),
        decreases n - i,
    ))]
    while i < n - 1 {
        if !writes_none(&steps[i]) {
            return None;
        }
        i += 1;
    }
    proof! {
        assert(parameters@.map_values(|one: &str| one@) =~= seq!["array"@, "asArray"@, "function"@, "var"@]);
        assert(array_in(*array) == Some(name@));
        assert(steps@.take(n - 1) =~= steps@.drop_last());
    }
    Some((name, var, to, steps, n - 1, assignment))
}

#[verus_verify]
impl Lowerer<'_> {
    /// The values of the assignment for the elements of a list that pass.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH - 1,
            var@.len() > 0,
            count < steps@.len(),
            forall|other: Text| #[trigger] cols.layout().elements.contains_key(other) && other != var@
                ==> cols.layout().elements[other] != var@,
        ensures
            final(self).as_before(*old(self)),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            r matches Some(made) ==> forall|q: Asked, w: World, s: Scope|
                #![trigger old(self).place(*cols).sees(q, w, s)]
                old(self).place(*cols).sees(q, w, s) ==> one_strings_made(
                    q,
                    x_array(),
                    var@,
                    to@,
                    *expr,
                    old(self).depth as nat + 1,
                ),
            r matches Some(made) ==> forall|q: Asked, w: World, s: Scope, from: Value|
                #![trigger old(self).place(*cols).sees(q, w, s), worth(w, source, s, from)]
                old(self).place(*cols).sees(q, w, s) && worth(w, source, s, from) && !(from is Missing)
                    && (forall|i: int|
                    0 <= i < items_of_value(from).len() ==> one_string(
                        #[trigger] items_of_value(from)[i],
                    )) ==> worth(
                    w,
                    made,
                    s,
                    Value::List(
                        present(
                            items_of_value(from).filter(
                                passes(q, var@, steps@.take(count as int), old(self).depth as nat + 1),
                            ).map_values(
                                made_of(q, var@, to@, *expr, old(self).depth as nat + 1),
                            ),
                        ),
                    ),
                ),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "most of its lines are its proof")
    )]
    fn eval_made(
        &mut self,
        (var, to): (&str, &str),
        (steps, count, expr): (&[Step], usize, &Expr),
        source: Term,
        cols: &Columns,
        at: ByteSpan,
    ) -> Option<Term> {
        proof_decl! {
            let ghost place = self.place(*cols);
        }
        // The function stands one deeper than the call.
        self.depth += 1;
        let test = if count == 0 {
            None
        } else {
            match self.element_tests(steps, count, var, cols) {
                Some(test) => Some(test),
                None => {
                    self.depth -= 1;
                    return None;
                }
            }
        };
        let each_value = self.element_value(expr, var, cols);
        self.depth -= 1;
        proof_decl! {
            let ghost mut settled_g: Predicate = arbitrary();
            let ghost mut called_g: Term = arbitrary();
            let ghost mut made_g: Predicate = arbitrary();
            let ghost mut passes_g: Option<Predicate> = None;
        }
        let kept = match test {
            Some(test) => {
                proof! { passes_g = Some(test); }
                let settled = Predicate::settle(test);
                proof! { made_g = settled; }
                let settled = placed::put(&self.s, settled, at);
                proof! { settled_g = settled; }
                let kept = filtered(source, var, settled);
                proof! { called_g = kept; }
                term(&self.s, kept, at)
            }
            None => source,
        };
        proof_decl! { let ghost kept_g = kept; }
        let in_place = var == to;
        proof_decl! { let ghost mut made_term: Term = arbitrary(); }
        let written = if in_place {
            let element = self.element_term(var, at);
            proof_decl! { let ghost element_g = element; }
            let args = vec![each_value, element];
            proof! { assert(args@ =~= seq![each_value, element_g]); }
            let either = Term::call("coalesce", args);
            proof_decl! { let ghost called = either; }
            let either = term(&self.s, either, at);
            proof! {
                assert forall|w: World, here: Scope, v: Value, u: Value|
                    #![trigger worth(w, each_value, here, v), worth(w, element_g, here, u)]
                    worth(w, each_value, here, v) && worth(w, element_g, here, u) implies worth(w, either, here,
                        if v is Missing { u } else { v }) by {
                    lemma_first_there(w, called, each_value, element_g, here, v, u);
                }
            }
            proof! { made_term = element_g; }
            either
        } else {
            each_value
        };
        proof_decl! { let ghost written_g = written; }
        let made = mapped(kept, var, written);
        proof_decl! { let ghost mapped_g = made; }
        // The node of the assignment stands at the assignment's own place.
        let made = term(&self.s, made, steps[count].at);
        proof! {
            let (query, layout) = (self.query@, cols.layout());
            let depth = old(self).depth as nat + 1;
            let tests = steps@.take(count as int);
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s)
                implies one_strings_made(q, x_array(), var@, to@, *expr, depth) by {
                let make_of = made_of(q, var@, to@, *expr, depth);
                assert(crate::told::alike(s, s));
                assert forall|u: Value| one_string(u) implies one_string(#[trigger] make_of(u)) by {
                    let here = s.element(0, var@, u);
                    assert(worth(w, each_value, here, value(bound(q, var@, u), *expr, depth)));
                }
            }
            assert forall|q: Asked, w: World, s: Scope, from: Value|
                #![trigger place.sees(q, w, s), worth(w, source, s, from)]
                place.sees(q, w, s) && worth(w, source, s, from) && !(from is Missing)
                    && (forall|i: int|
                    0 <= i < items_of_value(from).len() ==> one_string(
                        #[trigger] items_of_value(from)[i],
                    )) implies worth(
                    w,
                    made,
                    s,
                    Value::List(
                        present(
                            items_of_value(from).filter(passes(q, var@, tests, depth)).map_values(
                                made_of(q, var@, to@, *expr, depth),
                            ),
                        ),
                    ),
                ) by {
                let hold = passes(q, var@, tests, depth);
                let make_of = made_of(q, var@, to@, *expr, depth);
                let items = items_of_value(from);
                let left = items.filter(hold);
                assert(crate::told::alike(s, s));
                match passes_g {
                    Some(passing) => {
                        assert forall|i: int| 0 <= i < items.len() implies true_when(
                            w,
                            settled_g,
                            s.element(0, var@, #[trigger] items[i]),
                            hold(items[i]),
                        ) by {
                            let u = items[i];
                            let here = s.element(0, var@, u);
                            let each = forall|j: int| 0 <= j < count ==> super::super::super::meaning::step_holds(bound(q, var@, u), #[trigger] steps@[j], depth);
                            assert(true_when(w, passing, here, each));
                            assert(hold(u) == each) by {
                                assert forall|j: int| 0 <= j < count implies steps@[j] == #[trigger] tests[j] by {}
                                if each {
                                    assert forall|j: int| 0 <= j < tests.len() implies super::super::super::meaning::step_holds(bound(q, var@, u), #[trigger] tests[j], depth) by {
                                        assert(tests[j] == steps@[j]);
                                    }
                                }
                                if hold(u) {
                                    assert forall|j: int| 0 <= j < count implies super::super::super::meaning::step_holds(bound(q, var@, u), #[trigger] steps@[j], depth) by {
                                        assert(tests[j] == steps@[j]);
                                    }
                                }
                            }
                            assert forall|p: means::Predicate| #[trigger] says(settled_g.formal(), p) implies crate::told::tells(w, p, here, hold(u)) by {
                                assert(says(made_g.formal(), p));
                                let of = *p->Settle_0;
                                assert(says(passing.formal(), of));
                                lemma_settle_tells(w, of, here, hold(u));
                            }
                        }
                        lemma_kept_worth(w, called_g, source, var@, settled_g, s, from, hold);
                        assert(worth(w, kept_g, s, Value::List(left)));
                    }
                    None => {
                        lemma_all_kept(items, hold);
                        assert(items_of_value(from) == left);
                    }
                }
                let before = if passes_g is Some { Value::List(left) } else { from };
                assert(worth(w, kept_g, s, before));
                assert(items_of_value(before) == left);
                assert forall|i: int| 0 <= i < left.len() implies worth(
                    w,
                    written_g,
                    s.element(0, var@, #[trigger] left[i]),
                    make_of(left[i]),
                ) by {
                    let u = left[i];
                    assert(left.contains(u));
                    items.lemma_filter_contains_rev(hold, u);
                    assert(one_string(u));
                    let here = s.element(0, var@, u);
                    let v = value(bound(q, var@, u), *expr, depth);
                    assert(worth(w, each_value, here, v));
                    assert(one_string(v));
                    if in_place {
                        assert(worth(w, made_term, here, u));
                    }
                }
                lemma_mapped_worth(w, mapped_g, kept_g, var@, written_g, s, before, make_of);
                let out = Value::List(present(left.map_values(make_of)));
                assert(over_each(before, make_of) == out);
            }
        }
        Some(made)
    }

    /// What the column of the output array is set to: the values of the assignment for the
    /// elements that pass, or LogScale's answer where an array of fields has more elements
    /// than are read.
    /// Of an array that is held as fields: the value that was made of the elements read, or
    /// `LogScale`'s answer where the array has more of them.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            name@.len() > 0,
            !cols.layout().lists.contains(list_column(name@)),
        ensures
            final(self).as_before(*old(self)),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            forall|w: World, s: Scope, x: Value|
                #![trigger old(self).place(*cols).sees(asked(ground(w), old(self).query@, cols.layout(), s.row), w, s), worth(w, made, s, x)]
                old(self).place(*cols).sees(asked(ground(w), old(self).query@, cols.layout(), s.row), w, s)
                    && worth(w, made, s, x) ==> worth(
                    w,
                    r,
                    s,
                    if first_from(
                        of_asked(asked(ground(w), old(self).query@, cols.layout(), s.row)),
                        name@,
                        0,
                    ) == 17 {
                        unsaid_value(
                            asked(ground(w), old(self).query@, cols.layout(), s.row),
                            "array:eval"@,
                            ats.0,
                        )
                    } else {
                        x
                    },
                ),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn or_asked_if_longer(
        &mut self,
        made: Term,
        name: &str,
        cols: &Columns,
        ats: (ByteSpan, ByteSpan),
    ) -> Term {
        proof_decl! {
            let ghost place = self.place(*cols);
            let ghost (query, layout) = (self.query@, cols.layout());
            let ghost made_of_elements = made;
        }
        let (call_at, at) = ats;
        let first = self.first_missing(name, cols, at);
        let past = self.whole(i64::from(ELEMENTS + 1), at);
        proof_decl! { let ghost (counted, bound_to) = (first, past); }
        let more = self.compared_whole(&first, Op::Eq(None), past, at);
        proof_decl! { let ghost test_more = more; }
        let asked_for = self.boxed_term(call_at, "array:eval", Why::Unsupported, cols);
        proof_decl! { let ghost answered = asked_for; }
        let r = self.filtered_or_asked(more, asked_for, made, at);
        proof! {
            reveal(counts_first);
            reveal(compares_to);
            assert forall|w: World, s: Scope, x: Value|
                #![trigger place.sees(asked(ground(w), query, layout, s.row), w, s), worth(w, made_of_elements, s, x)]
                place.sees(asked(ground(w), query, layout, s.row), w, s) && worth(w, made_of_elements, s, x)
                    implies worth(w, r, s, if first_from(of_asked(asked(ground(w), query, layout, s.row)), name@, 0) == 17 {
                        unsaid_value(asked(ground(w), query, layout, s.row), "array:eval"@, call_at)
                    } else {
                        x
                    }) by {
                let q = asked(ground(w), query, layout, s.row);
                let n = first_from(of_asked(q), name@, 0);
                lemma_first_from(of_asked(q), name@, 0);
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
                assert(worth(w, answered, s, unsaid_value(q, "array:eval"@, call_at)));
            }
        }
        r
    }

    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH - 1,
            name@.len() > 0,
            into ==> cols.layout().lists.contains(list_column(to@)),
            var@.len() > 0,
            count < steps@.len(),
            forall|other: Text| #[trigger] cols.layout().elements.contains_key(other) && other != var@
                ==> cols.layout().elements[other] != var@,
        ensures
            final(self).as_before(*old(self)),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            r matches Some(made) ==> forall|w: World, s: Scope|
                #![trigger old(self).place(*cols).sees(asked(ground(w), old(self).query@, cols.layout(), s.row), w, s)]
                old(self).place(*cols).sees(asked(ground(w), old(self).query@, cols.layout(), s.row), w, s)
                    && sound(ground(w), old(self).query@, cols.layout(), s.row) ==> {
                    &&& worth(
                        w,
                        made,
                        s,
                        if into {
                            evals_into(
                                asked(ground(w), old(self).query@, cols.layout(), s.row),
                                name@,
                                var@,
                                to@,
                                steps@.take(count as int),
                                *expr,
                                old(self).depth as nat + 1,
                                call_at,
                            )
                        } else {
                            evals(
                                asked(ground(w), old(self).query@, cols.layout(), s.row),
                                name@,
                                var@,
                                to@,
                                steps@.take(count as int),
                                *expr,
                                old(self).depth as nat + 1,
                                call_at,
                            )
                        },
                    )
                    &&& one_strings_made(
                        asked(ground(w), old(self).query@, cols.layout(), s.row),
                        x_array(),
                        var@,
                        to@,
                        *expr,
                        old(self).depth as nat + 1,
                    )
                },
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn eval_value(
        &mut self,
        (name, var, to): (&str, &str, &str),
        (steps, count, expr): (&[Step], usize, &Expr),
        cols: &Columns,
        into: bool,
        call_at: ByteSpan,
        at: ByteSpan,
    ) -> Option<Term> {
        let listed_as_fields = !cols.lists.contains(name);
        proof! {
            lemma_list_columns_of(cols.lists.of(), name@);
            lemma_list_columns_of(cols.lists.of(), to@);
        }
        proof_decl! {
            let ghost place = self.place(*cols);
            let ghost (query, layout) = (self.query@, cols.layout());
            let ghost depth = old(self).depth as nat + 1;
            let ghost tests = steps@.take(count as int);
        }
        let source = if listed_as_fields {
            self.all_elements(name, cols, at)
        } else {
            self.elements_of_column(name, cols, at)
        };
        proof_decl! { let ghost source_g = source; }
        let made = self.eval_made((var, to), (steps, count, expr), source, cols, at)?;
        proof_decl! { let ghost alone = made; }
        let made = if into {
            self.merged_over(made, to, cols, at)
        } else {
            made
        };
        let r = if listed_as_fields {
            self.or_asked_if_longer(made, name, cols, (call_at, at))
        } else {
            made
        };
        proof! {
            assert forall|w: World, s: Scope| #[trigger] place.sees(asked(ground(w), query, layout, s.row), w, s)
                && sound(ground(w), query, layout, s.row)
                implies ({
                let q = asked(ground(w), query, layout, s.row);
                &&& worth(w, r, s, if into {
                    evals_into(q, name@, var@, to@, tests, *expr, depth, call_at)
                } else {
                    evals(q, name@, var@, to@, tests, *expr, depth, call_at)
                })
                &&& one_strings_made(q, x_array(), var@, to@, *expr, depth)
            }) by {
                let g = ground(w);
                let q = asked(g, query, layout, s.row);
                let from = if listed_as_fields {
                    choose|v: Value| #[trigger] worth(w, source_g, s, v) && holds_elements(q, name@, v)
                        && (q.cols.lists.contains(list_column(name@)) || gap(items_of_value(v), 0) == items_of_value(v).len())
                } else if read(q, list_column(name@)) is Missing {
                    Value::List(Seq::empty())
                } else {
                    read(q, list_column(name@))
                };
                assert(worth(w, source_g, s, from));
                let items = items_of_value(from);
                assert(!(from is Missing));
                if !listed_as_fields {
                    lemma_column_reads(g, query, layout, s.row, name@);
                    assert(items =~= elements_of(q, name@));
                }
                assert forall|i: int| 0 <= i < items.len() implies one_string(#[trigger] items[i]) by {}
                let out = Value::List(present(items.filter(passes(q, var@, tests, depth)).map_values(made_of(q, var@, to@, *expr, depth))));
                assert(worth(w, alone, s, out));
                if into {
                    if listed_as_fields {
                        lemma_gap(items, 0);
                    }
                    lemma_out_of_items(q, var@, to@, tests, *expr, depth, items);
                }
                let told = told_into(into, q, to@, out);
                assert(into ==> worth(w, made, s, told)) by {
                    assert(q.env == w.env);
                }
                assert(worth(w, made, s, told));
                if listed_as_fields {
                    lemma_first_from(of_asked(q), name@, 0);
                    if first_from(of_asked(q), name@, 0) != 17 {
                        assert forall|other: Text| one_string(#[trigger] field(q, other)) by {
                            lemma_field_seen(place, q, w, s, other);
                        }
                        lemma_held_items(q, name@, from);
                        assert(eval_items(q, name@) == items);
                        assert(worth(w, r, s, told));
                    }
                }
            }
        }
        Some(r)
    }

    /// `array:eval()` of an array, into an output that a list column can be, where it is
    /// proved; else the flow is as it was.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            call.name@ == "array:eval"@,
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
    pub(super) fn eval_array(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        let Some((name, var, to, steps, count, assignment)) = eval_asked(call) else {
            return false;
        };
        if self.depth >= DEPTH - 1
            || name.as_str().unicode_len() == 0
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
        let into = name != to;
        let value = self.eval_value(
            (&name, &var, &to),
            (steps, count, &assignment.value),
            &flow.cols,
            into,
            call.at,
            at,
        );
        let Some(value) = value else {
            return false;
        };
        proof_decl! {
            let ghost (query, layout, depth) = (self.query@, flow.cols.layout(), old(self).depth as nat);
            let ghost tests = steps@.take(count as int);
            let ghost says: spec_fn(Asked) -> Value = |q: Asked| if name@ == to@ {
                evals(q, name@, var@, to@, tests, *assignment.value, depth + 1, call.at)
            } else {
                evals_into(q, name@, var@, to@, tests, *assignment.value, depth + 1, call.at)
            };
            let ghost does = eval_does(query, layout, depth, name@, var@, to@, tests, *assignment, call.at);
        }
        proof! {
            assert forall|g: Ground, row: Record, new: Record|
                #![trigger list_set(row, new, to@, says(asked(g, query, layout, row))), sound(g, query, layout, row)]
                sound(g, query, layout, row) && vendors(g) && a_run(g) && list_set(row, new, to@, says(asked(g, query, layout, row)))
                    implies sound(g, query, list_in(layout, to@), new) && exists|made: Event| #[trigger]
                    does(g, event_of(g, query, layout, row), made) && alike(
                        made,
                        event_of(g, query, list_in(layout, to@), new),
                    ) by {
                let w = choose|w: World| admits(w.module, w.env) && #[trigger] ground(w) == g;
                let here = Scope {
                    row,
                    ..Scope::empty(Site {
                        run: opentide_semantics::env::RunId::Nth(0),
                        way: Seq::empty(),
                    })
                };
                let q = asked(g, query, layout, row);
                assert(place.sees(q, w, here));
                assert(one_strings_made(q, x_array(), var@, to@, *assignment.value, depth + 1));
                if name@ == to@ {
                    lemma_eval_gives(g, query, layout, row, new, depth, name@, var@, to@, tests, *assignment, call.at);
                } else if layout.lists.contains(list_column(name@)) {
                    lemma_eval_into(g, query, layout, row, new, depth, name@, var@, to@, tests, *assignment, call.at);
                } else {
                    lemma_eval_fields_into(g, query, layout, row, new, depth, name@, var@, to@, tests, *assignment, call.at);
                }
            }
        }
        proof_with! { Ghost(says), Ghost(does) }
        self.list_node(flow, &to, value, at);
        proof! {
            let layout = cols.layout();
            let s = each_by(eval_does(self.query@, layout, self.depth as nat, name@, var@, to@, steps@.take(count as int), *assignment, call.at));
            reveal_strlit("split");
            reveal_strlit("splitString");
            reveal_strlit("array:filter");
            reveal_strlit("array:eval");
            assert("split"@.len() != "array:eval"@.len());
            assert("splitString"@.len() != "array:eval"@.len());
            assert("array:filter"@.len() != "array:eval"@.len());
            assert(array_eval_means(self.query@, layout, *call, self.depth as nat, s));
            assert(array_means(self.query@, layout, *call, self.depth as nat, s, flow.cols.layout()));
        }
        true
    }
}

verus! {

/// A filter that holds of every value keeps them all.
proof fn lemma_all_kept(items: Seq<Value>, hold: spec_fn(Value) -> bool)
    requires
        forall|i: int| 0 <= i < items.len() ==> #[trigger] hold(items[i]),
    ensures
        items.filter(hold) == items,
    decreases items.len(),
{
    reveal(Seq::filter);
    if items.len() > 0 {
        assert forall|i: int| 0 <= i < items.drop_last().len() implies #[trigger] hold(
            items.drop_last()[i],
        ) by {
            assert(items.drop_last()[i] == items[i]);
        }
        lemma_all_kept(items.drop_last(), hold);
        assert(items.drop_last().push(items.last()) =~= items);
        assert(hold(items[items.len() - 1]));
    }
}

} // verus!
