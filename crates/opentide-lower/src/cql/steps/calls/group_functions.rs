//! `groupBy()` by named fields with functions, `function=[count(), max(n)]` or one function
//! other than the count of rows that `groups` has: `count(field)`, `min()`, `max()` or `avg()`, each
//! under a name of its own that is none of the fields.
//!
//! It is one `group` node with an aggregate for each function, and
//! `cql::flow::aggregates::general` says what that node gives. The keys and the limit of
//! groups are those of `groups`.
//!
//! Every other form goes to `aggregate_rest`, which is not proved yet.
use opentide_core::ByteSpan;
use opentide_cql::reading::{Arg, Call, Given, Kind};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Aggregate;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{From, Keys, Limit, Plan};
use crate::placed;
use crate::words::{MissingKey, OnEmpty, PastGroups};

#[cfg(verus_keep_ghost)]
use super::super::super::flow;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::general::general_node;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::general_meant::{answers, lemma_general_flows};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::general_rows::{
    gives_row, grouped_to, lemma_answers, lemma_list_row_given,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::groups::{can_group, text_said};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::members::says_in;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::lemma_columns_apart;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds::Said;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_list::{
    Worth, lemma_read_names, numeric, own_names, reads_as_column, said_by, sayable,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_list::{lemma_more_run, lemma_no_run};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::layouts::{lemma_sets_in, sets_in};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sets::lemma_as_flows;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Layout, args_of, argument, column_of, is_array, items_of};
use super::super::super::names::Names;
#[cfg(verus_keep_ghost)]
use super::super::super::names::texts_of;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::aggregates;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::aggregates::{
    Reading, alone, as_function, called_reading, function_read, functions_of, gathered,
    group_by_read, item_reading, list_reading, number_in, one_field_of, stats_of, unparened,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::calls::aggregate_means;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::{
    names_given, of_parameters, once_each, rows_asked,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Asked, Event, Events};
use super::super::super::{Columns, DEPTH, Flow, Lowerer};
#[cfg(verus_keep_ghost)]
use super::super::chain::staged;
use super::super::folds::grouped_columns;
use super::super::written::{each_once, given, items_in, names_written, without_parens};
use super::collects::{collected_at, one_collected};
#[cfg(verus_keep_ghost)]
use super::collects::{collected_parts, lemma_collected_flows};
use super::groups::groups_written;
use super::latest::events_by_time;
use super::lists::{
    Column, Function, columns_of_item, columns_read, latest_among, named_already, take_columns,
};
#[cfg(verus_keep_ghost)]
use super::lists::{
    all_written, lemma_columns_named, lemma_latest_names, lemma_read_items, lemma_read_list, named,
    names_of, readings, worth_of, worths_of, written_as, written_in,
};
#[cfg(verus_keep_ghost)]
use super::lists::{grouped_as, grouped_said};
use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

/// The groups `groupBy()` keeps unless told (functions-groupby).
#[verus_verify]
pub(super) const UNLESS_TOLD: u32 = 20_000;

verus! {

/// Whether this name has the column of a count.
pub(super) open spec fn of_a_count(columns: Seq<Column>, name: Text) -> bool {
    exists|j: int|
        0 <= j < columns.len() && (#[trigger] columns[j]).of is Count && columns[j].name@ == name
}

/// What the column of each function says.
pub(super) open spec fn said_of(columns: Seq<Column>) -> Seq<Said> {
    worths_of(columns).map_values(|w: Worth| said_by(w))
}

/// `groupBy()` with a function that gives more rows gives those of the one that gives fewer.
proof fn lemma_group_by_more(
    q: Asked,
    before: Events,
    fields: Seq<Text>,
    fewer: aggregates::Function,
    more: aggregates::Function,
    most: nat,
    after: Events,
)
    requires
        forall|e: Events, r: Events| #[trigger] fewer(e, r) ==> more(e, r),
        aggregates::group_by(q, before, fields, fewer, most, after),
    ensures
        aggregates::group_by(q, before, fields, more, most, after),
{
    assert forall|inputs: Seq<Events>, labels: Seq<Event>| #[trigger]
        aggregates::per_group(inputs, labels, fewer, after) implies aggregates::per_group(
        inputs,
        labels,
        more,
        after,
    ) by {
        let (given, parts) = choose|given: Seq<Events>, parts: Seq<Events>| #[trigger]
            aggregates::group_rows(inputs, labels, fewer, given, parts) && after == parts.flatten();
        assert(aggregates::group_rows(inputs, labels, more, given, parts));
    }
}

/// Whether the `function=` of these arguments is read, and gives the rows of these functions.
pub(super) open spec fn read_gives(
    cols: Layout,
    args: Seq<(Text, Arg)>,
    depth: nat,
    of: Seq<Reading>,
) -> bool {
    function_read(cols, args, depth) matches Some(read) && forall|
        q: Asked,
        before: Events,
        after: Events,
    |
        aggregates::stats(q, before, functions_of(q, of), after) ==> #[trigger] (read.gives)(
            q,
            before,
            after,
        )
}

/// How `groupBy()` with these functions is read.
pub(super) proof fn lemma_functions_read(
    cols: Layout,
    args: Seq<(Text, Arg)>,
    depth: nat,
    within: Arg,
    deep: nat,
    columns: Seq<Column>,
    fields: Seq<Text>,
    most: nat,
) -> (reading: Reading)
    requires
        depth < DEPTH,
        deep < DEPTH,
        all_written(items_of(within), columns),
        read_gives(cols, args, depth, readings(cols, items_of(within), deep)),
        argument(args, "field"@) is Some,
        names_given(args, "field"@) == Some(fields),
        forall|f: int| 0 <= f < fields.len() ==> (#[trigger] fields[f]).len() > 0,
        of_parameters(args, seq!["field"@, "function"@, "limit"@]),
        once_each(args),
        number_in(
            args,
            "limit"@,
            aggregates::group_limit_default(),
            1,
            Some(1000000),
            Some(1000000),
        ) == Some(most),
    ensures
        called_reading(cols, "groupBy"@, args, false, depth) == Some(reading),
        forall|q: Asked, before: Events, after: Events|
            aggregates::group_by(
                q,
                before,
                fields,
                as_function(q, stats_of(readings(cols, items_of(within), deep))),
                most,
                after,
            ) ==> #[trigger] (reading.gives)(q, before, after),
{
    hide(stats_of);
    lemma_read_items(cols, items_of(within), deep, columns);
    lemma_read_list(cols, items_of(within), deep);
    let inner = stats_of(readings(cols, items_of(within), deep));
    let given = function_read(cols, args, depth)->0;
    let read = group_by_read(cols, args, false, depth);
    assert(read is Some) by {
        reveal_with_fuel(group_by_read, 2);
    }
    reveal_strlit("appendAggregation");
    reveal_strlit("groupBy");
    reveal_strlit("count");
    reveal_strlit("sum");
    reveal_strlit("avg");
    reveal_strlit("min");
    reveal_strlit("max");
    reveal_strlit("range");
    reveal_strlit("stdDev");
    reveal_strlit("percentile");
    reveal_strlit("collect");
    reveal_strlit("selectLast");
    reveal_strlit("selectFromMax");
    reveal_strlit("selectFromMin");
    reveal_strlit("array:union");
    reveal_strlit("array:intersection");
    reveal_strlit("head");
    reveal_strlit("tail");
    reveal_strlit("sort");
    reveal_strlit("table");
    reveal_strlit("stats");
    assert("groupBy"@[0] == 'g' && "collect"@[0] == 'c');
    reveal_with_fuel(called_reading, 2);
    assert(called_reading(cols, "groupBy"@, args, false, depth) == read);
    let reading = read->Some_0;
    assert forall|q: Asked, before: Events, after: Events|
        aggregates::group_by(
            q,
            before,
            fields,
            as_function(q, inner),
            most,
            after,
        ) implies #[trigger] (reading.gives)(q, before, after) by {
        reveal(stats_of);
        assert forall|e: Events, r: Events| #[trigger]
            as_function(q, inner)(e, r) implies as_function(q, given)(e, r) by {
            assert(aggregates::stats(
                q,
                e,
                functions_of(q, readings(cols, items_of(within), deep)),
                r,
            ));
        }
        lemma_group_by_more(
            q,
            before,
            fields,
            as_function(q, inner),
            as_function(q, given),
            most,
            after,
        );
    }
    reading
}

/// What the rows of a `group` by these fields with these functions answer.
pub(super) proof fn lemma_functions_answer(
    cols: Layout,
    depth: nat,
    items: Seq<Arg>,
    columns: Seq<Column>,
    fields: Seq<Text>,
    t: flow::Shape,
)
    requires
        depth < DEPTH,
        all_written(items, columns),
        fields.len() > 0,
        fields.no_duplicates(),
        forall|f: int|
            0 <= f < fields.len() ==> (#[trigger] fields[f]).len() > 0 && fields[f]
                != aggregates::count_as() && !names_of(columns).contains(fields[f]),
        t.cols == sets_in(gathered(), grouped_to(fields, names_of(columns), worths_of(columns))),
        forall|g: Ground, row: Record|
            (forall|c: Text| #[trigger]
                of_a_count(columns, c) ==> !(value_at(row, column_of(c)) is Missing))
                ==> #[trigger] (t.also)(g, row),
    ensures
        can_group(fields),
        (fields + names_of(columns)).no_duplicates(),
        t.cols.elements == Map::<Text, Text>::empty(),
        forall|g: Ground| #[trigger]
            answers(
                g,
                t,
                fields,
                names_of(columns),
                said_of(columns),
                as_function(rows_asked(g), stats_of(readings(cols, items, depth))),
            ),
{
    hide(stats_of);
    hide(answers);
    let (names, worths) = (names_of(columns), worths_of(columns));
    let of = readings(cols, items, depth);
    lemma_read_items(cols, items, depth, columns);
    lemma_latest_names(cols, items, depth, columns);
    assert forall|j: int| 0 <= j < names.len() implies sayable(#[trigger] worths[j], names[j]) by {
        assert(worths[j] == worth_of(columns[j]));
        assert(names[j] == columns[j].name@);
        lemma_read_names(of, names, worths);
    }
    let both = fields + names;
    assert(own_names(both)) by {
        assert(own_names(names));
        assert forall|a: int, b: int|
            0 <= a < both.len() && 0 <= b < both.len() && a != b implies both[a] != both[b] by {
            if a < fields.len() && b >= fields.len() {
                assert(names.contains(names[b - fields.len()]));
                assert(!names.contains(fields[a]));
            } else if b < fields.len() && a >= fields.len() {
                assert(names.contains(names[a - fields.len()]));
                assert(!names.contains(fields[b]));
            }
        }
        assert forall|k: int| 0 <= k < both.len() implies (#[trigger] both[k]).len() > 0 by {
            if k < fields.len() {
                assert(fields[k].len() > 0);
            }
        }
    }
    assert(t.cols.elements == Map::<Text, Text>::empty()) by {
        let to = grouped_to(fields, names, worths_of(columns));
        assert forall|k: int| 0 <= k < to.len() implies flow::columns::can_set(
            gathered(),
            (#[trigger] to[k]).0,
        ) by {
            assert(to[k].0 == both[k]);
        }
        lemma_sets_in(gathered(), to);
    }
    // Every count is there.
    assert forall|g: Ground, row: Record|
        (forall|j: int|
            0 <= j < names.len() && (#[trigger] worths[j]) is Count ==> !(value_at(
                row,
                column_of(names[j]),
            ) is Missing)) implies #[trigger] (t.also)(g, row) by {
        assert forall|c: Text| #[trigger] of_a_count(columns, c) implies !(value_at(
            row,
            column_of(c),
        ) is Missing) by {
            let j = choose|j: int|
                0 <= j < columns.len() && (#[trigger] columns[j]).of is Count && columns[j].name@
                    == c;
            assert(worths[j] is Count);
            assert(names[j] == c);
        }
    }
    assert forall|g: Ground| #[trigger]
        answers(
            g,
            t,
            fields,
            names,
            said_of(columns),
            as_function(rows_asked(g), stats_of(of)),
        ) by {
        lemma_list_row_given(of, g, names, worths);
        lemma_answers(g, t, fields, names, worths, stats_of(of));
    }
}

} // verus!

verus! {

/// Whether an argument is `stats(function=…)` with this list.
pub(super) open spec fn stats_around(arg: Arg, list: Arg) -> bool {
    arg.is matches Given::Expr(x) && x.is matches Kind::Call(c) && !c.negated && c.name@ == "stats"@
        && !c.stray && argument(args_of(c), "function"@) == Some(list) && of_parameters(
        args_of(c),
        seq!["function"@],
    ) && once_each(args_of(c))
}

/// `stats([…])` as the one function of `groupBy()` gives what its list gives: of one
/// function, `stats()` may give that function's rows.
proof fn lemma_stats_within(cols: Layout, function: Arg, list: Arg, depth: nat)
    requires
        stats_around(function, list),
        depth + 1 < DEPTH,
        is_array(list),
        forall|i: int|
            0 <= i < items_of(list).len() ==> (#[trigger] item_reading(
                cols,
                items_of(list)[i],
                depth + 1,
            )) is Some,
    ensures
        list_reading(cols, items_of(function), depth) matches Some(outer) && forall|
            q: Asked,
            before: Events,
            after: Events,
        |
            aggregates::stats(
                q,
                before,
                functions_of(q, readings(cols, items_of(list), depth + 1)),
                after,
            ) ==> #[trigger] (outer.gives)(q, before, after),
{
    hide(stats_of);
    hide(aggregates::stats);
    lemma_read_list(cols, items_of(list), depth + 1);
    let inner = stats_of(readings(cols, items_of(list), depth + 1));
    let args = match function.is {
        Given::Expr(x) => match x.is {
            Kind::Call(c) => args_of(c),
            _ => Seq::empty(),
        },
        _ => Seq::empty(),
    };
    reveal_strlit("stats");
    reveal_strlit("count");
    reveal_strlit("sum");
    reveal_strlit("avg");
    reveal_strlit("min");
    reveal_strlit("max");
    reveal_strlit("range");
    reveal_strlit("stdDev");
    reveal_strlit("percentile");
    reveal_strlit("collect");
    reveal_strlit("selectLast");
    reveal_strlit("selectFromMax");
    reveal_strlit("selectFromMin");
    reveal_strlit("array:union");
    reveal_strlit("array:intersection");
    reveal_strlit("head");
    reveal_strlit("tail");
    reveal_strlit("sort");
    reveal_strlit("table");
    assert("stats"@[0] == 's' && "stats"@[1] == 't');
    assert("count"@[0] == 'c' && "range"@[0] == 'r' && "table"@[0] == 't');
    assert(one_field_of("stats"@) is None);
    assert(called_reading(cols, "stats"@, args, false, depth + 1) == list_reading(
        cols,
        items_of(list),
        depth + 1,
    )) by {
        reveal_with_fuel(called_reading, 2);
        reveal_with_fuel(function_read, 2);
        reveal_with_fuel(unparened, 2);
    }
    assert(item_reading(cols, function, depth) == Some(inner)) by {
        reveal_with_fuel(item_reading, 2);
    }
    assert(items_of(function) =~= seq![function]);
    lemma_read_list(cols, items_of(function), depth);
    let of = readings(cols, items_of(function), depth);
    assert(of.len() == 1 && of[0] == inner);
    let outer = stats_of(of);
    assert forall|q: Asked, before: Events, after: Events|
        aggregates::stats(
            q,
            before,
            functions_of(q, readings(cols, items_of(list), depth + 1)),
            after,
        ) implies #[trigger] (outer.gives)(q, before, after) by {
        reveal(stats_of);
        reveal(aggregates::stats);
        let functions = functions_of(q, of);
        assert(functions.len() == 1 && functions[0] == as_function(q, inner));
        assert(aggregates::gives(functions[0], before, after));
    }
}

/// What `function=` gives, whether the list stands there or in a `stats()`.
pub(super) proof fn lemma_read_of(
    cols: Layout,
    args: Seq<(Text, Arg)>,
    depth: nat,
    within: Arg,
    list: Arg,
    deep: nat,
    level: nat,
    columns: Seq<Column>,
)
    requires
        argument(args, "function"@) matches Some(function) && unparened(function, depth) == (
            within,
            deep,
        ),
        depth <= deep < DEPTH,
        list == within && level == deep || level == deep + 1 && level < DEPTH && stats_around(
            within,
            list,
        ) && is_array(list),
        all_written(items_of(list), columns),
    ensures
        read_gives(cols, args, depth, readings(cols, items_of(list), level)),
{
    hide(stats_of);
    hide(aggregates::stats);
    let items = items_of(list);
    let of = readings(cols, items, level);
    lemma_read_items(cols, items, level, columns);
    if level == deep {
        lemma_read_list(cols, items, deep);
        assert(function_read(cols, args, depth) == Some(stats_of(of))) by {
            reveal_with_fuel(function_read, 2);
        }
        let read = stats_of(of);
        assert forall|q: Asked, before: Events, after: Events|
            aggregates::stats(q, before, functions_of(q, of), after) implies #[trigger] (
        read.gives)(q, before, after) by {
            reveal(stats_of);
        }
    } else {
        lemma_stats_within(cols, within, list, deep);
        assert(function_read(cols, args, depth) == list_reading(cols, items_of(within), deep)) by {
            reveal_with_fuel(function_read, 2);
        }
    }
}

} // verus!

/// The list of `stats(function=[…])`.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r matches Some(list) ==> stats_around(*arg, *list) && is_array(*list),
)]
pub(super) fn stats_list_of(arg: &Arg) -> Option<&Arg> {
    let Given::Expr(x) = &arg.is else {
        return None;
    };
    let Kind::Call(call) = &x.is else {
        return None;
    };
    let parameters = ["function"];
    if call.negated || call.stray || call.name.as_str() != "stats" || !each_once(call, &parameters)
    {
        return None;
    }
    proof! {
        reveal_strlit("function");
        assert(parameters@.map_values(|one: &str| one@) =~= seq!["function"@]);
    }
    let list = given(call, "function")?;
    items_in(list)?;
    Some(list)
}

/// The columns of the one function that stands without a list.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r matches Some(columns) ==> all_written(seq![*item], columns@),
)]
pub(super) fn column_alone(item: &Arg) -> Option<Vec<Column>> {
    let mut more = columns_of_item(item)?;
    let mut columns: Vec<Column> = Vec::new();
    proof_decl! { let ghost run = more@; }
    proof! { assert(names_of(columns@) =~= Seq::empty()); }
    take_columns(&mut columns, &mut more)?;
    proof! {
        let cuts = seq![0int, columns@.len() as int];
        assert(columns@ =~= run);
        assert(columns@.subrange(0, columns@.len() as int) =~= run);
        lemma_no_run();
        lemma_more_run(seq![0int], 0, 0, columns@.len());
        assert(cuts =~= seq![0int].push(columns@.len() as int));
        assert(written_as(seq![*item][0], columns@.subrange(cuts[0], cuts[1])));
        assert(written_in(seq![*item], columns@, cuts));
    }
    Some(columns)
}

/// The names that have the columns of a count, which every row has.
#[verus_verify]
#[verus_spec(r =>
    ensures
        forall|c: Text| #[trigger] texts_of(r@).contains(c) ==> of_a_count(columns@, c),
)]
fn count_names(columns: &[Column]) -> Vec<String> {
    let mut counted: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            forall|k: int| 0 <= k < counted@.len() ==> of_a_count(columns@, (#[trigger] counted@[k])@),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        if let Function::Count(..) = &columns[i].of {
            let name = columns[i].name.clone();
            proof_decl! { let ghost was = counted@; }
            counted.push(name);
            proof! {
                assert forall|k: int| 0 <= k < counted@.len() implies of_a_count(
                    columns@,
                    (#[trigger] counted@[k])@,
                ) by {
                    if k < was.len() {
                        assert(counted@[k] == was[k]);
                    } else {
                        assert(columns@[i as int].of is Count);
                    }
                }
            }
        }
        i += 1;
    }
    proof! {
        assert forall|c: Text| #[trigger] texts_of(counted@).contains(c) implies of_a_count(
            columns@,
            c,
        ) by {
            let k = choose|k: int| 0 <= k < texts_of(counted@).len() && texts_of(counted@)[k] == c;
            assert(counted@[k]@ == c);
        }
    }
    counted
}

/// The columns behind a grouping of named fields with these functions.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r.layout() == sets_in(gathered(), grouped_to(texts_of(names@), names_of(columns@), worths_of(columns@))),
        forall|c: Text| #[trigger] r.kept().0.contains(c) ==> of_a_count(columns@, c),
        r.kept().1.len() == 0,
)]
pub(super) fn grouped_by_columns(names: &[String], columns: &[Column]) -> Columns {
    proof_decl! { let ghost to = grouped_to(texts_of(names@), names_of(columns@), worths_of(columns@)); }
    let mut cols = grouped_columns();
    let mut next = 0;
    proof! { assert(to.take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= names@.len(),
            to == grouped_to(texts_of(names@), names_of(columns@), worths_of(columns@)),
            cols.layout() == sets_in(gathered(), to.take(next as int)),
            cols.kept().1.len() == 0,
        decreases names@.len() - next,
    ))]
    while next < names.len() {
        cols.set(names[next].as_str(), false);
        proof! {
            assert(to.take(next + 1).drop_last() =~= to.take(next as int));
            assert(to.take(next + 1).last() == (names@[next as int]@, false));
            reveal_with_fuel(sets_in, 2);
        }
        next += 1;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            to == grouped_to(texts_of(names@), names_of(columns@), worths_of(columns@)),
            cols.layout() == sets_in(gathered(), to.take(names@.len() + i)),
            cols.kept().1.len() == 0,
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        // The value that `selectLast()` takes may be any value.
        let number = !matches!(
            &columns[i].of,
            Function::Latest(_) | Function::Collected(..)
        );
        cols.set(columns[i].name.as_str(), number);
        proof! {
            let at = names@.len() + i;
            assert(to.take(at + 1).drop_last() =~= to.take(at));
            assert(worths_of(columns@)[i as int] == worth_of(columns@[i as int]));
            assert(number == numeric(worths_of(columns@)[i as int]));
            assert(to.take(at + 1).last() == (columns@[i as int].name@, number));
            reveal_with_fuel(sets_in, 2);
        }
        i += 1;
    }
    let counted = count_names(columns);
    proof! { assert(to.take((names@.len() + columns@.len()) as int) =~= to); }
    cols.present = Names::of_all(&counted);
    proof! {
        assert forall|c: Text| #[trigger] cols.kept().0.contains(c) implies of_a_count(columns@, c) by {
            assert(texts_of(counted@).contains(c));
        }
    }
    cols
}

#[verus_verify]
impl Lowerer<'_> {
    /// `groupBy()` by named fields with functions. Where the call is not of that form, the
    /// flow is as it was.
    #[verus_spec(r =>
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            call.name@ == "groupBy"@,
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            r ==> final(flow).told(final(self).query@, final(self).plans()) && staged(*final(flow)) && exists|
                s: flow::Stage,
            |
                aggregate_means(
                    old(self).query@,
                    old(flow).cols.layout(),
                    *call,
                    old(self).depth as nat,
                    s,
                    final(flow).cols.layout(),
                ) && final(flow).may() == #[trigger] flow::behind(old(flow).may(), s),
            !r ==> *final(flow) == *old(flow),
    )]
    #[expect(clippy::too_many_lines, reason = "most of its lines are its proof")]
    pub(in crate::cql) fn group_function_step(
        &mut self,
        call: &Call,
        flow: &mut Flow,
        at: ByteSpan,
    ) -> bool {
        proof! {
            reveal_strlit("field");
            reveal_strlit("limit");
            reveal_strlit("function");
            reveal_strlit("_count");
        }
        let parameters = ["field", "function", "limit"];
        if call.stray || !each_once(call, &parameters) || self.depth >= DEPTH {
            return false;
        }
        proof! {
            assert(parameters@.map_values(|one: &str| one@) =~= seq!["field"@, "function"@, "limit"@]);
        }
        let Some(function) = given(call, "function") else {
            return false;
        };
        // `function=([…])` is the list in the parentheses.
        let (within, deep) = without_parens(function, self.depth);
        if deep >= DEPTH || (deep > self.depth && deep + 1 >= DEPTH) {
            return false;
        }
        // `stats([…])` as the function gives what its list gives.
        let (under_stats, _level) = match stats_list_of(within) {
            Some(list) if deep + 2 < DEPTH => (list, deep + 1),
            _ => (within, deep),
        };
        let written = match items_in(under_stats) {
            Some(items) => columns_read(items.as_slice()),
            None => column_alone(under_stats),
        };
        let Some(columns) = written else {
            return false;
        };
        if given(call, "field").is_none() {
            return false;
        }
        if latest_among(columns.as_slice()) && !events_by_time(&flow.cols) {
            return false;
        }
        if !self.counts_texts(columns.as_slice(), &flow.cols, at) {
            return false;
        }
        let Some(names) = names_written(call, "field") else {
            return false;
        };
        if !self.grouped_texts(&names, &flow.cols, at) {
            return false;
        }
        // No function writes over a field of the key.
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= names@.len(),
                forall|k: int| 0 <= k < next ==> !names_of(columns@).contains((#[trigger] names@[k])@),
            decreases names@.len() - next,
        ))]
        while next < names.len() {
            if named_already(columns.as_slice(), names[next].as_str()) {
                return false;
            }
            next += 1;
        }
        // `collect()` writes under a scratch column, which no function and no key has.
        if !one_collected(columns.as_slice()) {
            return false;
        }
        let collected = collected_at(columns.as_slice());
        let scratch = if collected.is_some() {
            let sums = match collected {
                Some(c) => matches!(&columns[c].of, Function::Sum(..)),
                None => false,
            };
            let scratch = self.name(if sums { "sum" } else { "values" });
            if scratch.is_empty() || named_already(columns.as_slice(), scratch.as_str()) {
                return false;
            }
            let mut next = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    next <= names@.len(),
                    forall|k: int| 0 <= k < next ==> (#[trigger] names@[k])@ != scratch@,
                    self.query == old(self).query,
                    self.depth == old(self).depth,
                    self.plans() == old(self).plans(),
                decreases names@.len() - next,
            ))]
            while next < names.len() {
                if names[next] == scratch {
                    return false;
                }
                next += 1;
            }
            scratch
        } else {
            String::new()
        };
        let (limit, _most) = match given(call, "limit") {
            None => (Limit::by(From::Default, UNLESS_TOLD), UNLESS_TOLD),
            Some(arg) => {
                let Some(most) = groups_written(arg) else {
                    return false;
                };
                (Limit::stated(most), most)
            }
        };
        proof_decl! {
            let ghost was = *flow;
            let ghost (query, plans) = (self.query@, self.plans());
            let ghost s = was.shape(query);
            let ghost layout = was.cols.layout();
            let ghost fields = texts_of(names@);
            let ghost limited = limit.formal();
            let ghost made_names = names_of(columns@);
            let ghost worths = worths_of(columns@);
            let ghost items = items_of(*under_stats);
        }
        proof! {
            assert(all_written(items, columns@));
            lemma_columns_named(items, columns@);
            lemma_latest_names(layout, items, _level as nat, columns@);
        }
        let pairs = self.named_keys(&names, &flow.cols, at);
        proof_with! { Ghost(s) }
        let aggs = self.column_aggregates(columns.as_slice(), scratch.as_str(), &flow.cols);
        proof_decl! { let ghost functions = aggs@; }
        proof_decl! { let ghost keyed = pairs@; }
        let keys = Keys::by(pairs, MissingKey::Same);
        proof_decl! { let ghost (listed_keys, options) = (keys.of(), keys.options()); }
        proof_decl! {
            let ghost listed = aggs@.map_values(|one: Aggregate| crate::form::Value::formal(one));
        }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost under = input.formal(); }
        let grouped = input.group(keys, aggs, OnEmpty::None);
        proof_decl! { let ghost bare_node = grouped.formal(); }
        let group = grouped.at_most(limit, PastGroups::Partial);
        proof_decl! { let ghost node = group.formal(); }
        proof! {
            assert(keyed.len() == names@.len());
            assert(listed_keys == keyed);
            assert(options =~= seq![("missing_key"@, crate::words::MissingKey::Same.formal())]);
            let base = seq![
                ("input"@, under),
                ("keys"@, crate::made::each_pair(keyed)),
                ("missing_key"@, crate::words::MissingKey::Same.formal()),
                ("aggs"@, opentide_semantics::json::Json::List(listed)),
            ];
            assert(crate::made::nodes::is_node(bare_node, "group"@, base)) by {
                assert(crate::made::each(functions) =~= opentide_semantics::json::Json::List(
                    listed,
                ));
                assert(seq![("input"@, under), ("keys"@, crate::made::each_pair(listed_keys))]
                    + options + seq![("aggs"@, crate::made::each(functions))] + Seq::empty()
                    =~= base);
            }
            assert(limited == _most.formal() || limited == crate::made::nodes::by_whom(
                _most.formal(),
                From::Default,
            ));
            let more = seq![
                ("max_groups"@, limited),
                ("past"@, crate::words::PastGroups::Partial.formal()),
            ];
            assert(crate::made::nodes::is_node(node, "group"@, base + more));
            assert(base + more =~= seq![
                ("input"@, under),
                ("keys"@, crate::made::each_pair(keyed)),
                ("missing_key"@, crate::words::MissingKey::Same.formal()),
                ("aggs"@, opentide_semantics::json::Json::List(listed)),
                ("max_groups"@, limited),
                ("past"@, crate::words::PastGroups::Partial.formal()),
            ]);
        }
        flow.plan = placed::plan(&self.s, group, at);
        proof_decl! {
            let ghost placed_g = flow.plan.formal();
            let ghost mut set_g: Seq<(String, Term)> = Seq::empty();
            let ghost mut mapped_g = placed_g;
            let ghost mut again_g = placed_g;
            let ghost mut dropped_g = placed_g;
            let ghost mut gone_g: Seq<String> = Seq::empty();
        }
        if let Some(c) = collected {
            let (column, value) = match &columns[c].of {
                Function::Collected(field, separator) => (
                    stored(field.as_str()),
                    self.together_term(scratch.as_str(), separator.as_str(), at),
                ),
                Function::Sum(_) => (
                    stored(columns[c].name.as_str()),
                    self.sum_shown(scratch.as_str(), columns[c].at),
                ),
                _ => {
                    proof! { assert(false); }
                    return false;
                }
            };
            let set = vec![(column, value)];
            proof! { set_g = set@; }
            let input = std::mem::replace(&mut flow.plan, Plan::named(""));
            let mapped = input.map(set);
            proof! { mapped_g = mapped.formal(); }
            let again = placed::plan(&self.s, mapped, at);
            proof! { again_g = again.formal(); }
            let gone = vec![stored(scratch.as_str())];
            proof! { gone_g = gone@; }
            let dropped = again.without(gone);
            proof! { dropped_g = dropped.formal(); }
            flow.plan = placed::plan(&self.s, dropped, at);
        }
        self.closes(&flow.cols);
        let cols = grouped_by_columns(&names, columns.as_slice());
        flow.cols = cols;
        flow.aggregated = true;
        proof! {
            let (args, depth) = (args_of(*call), self.depth as nat);
            let of = readings(layout, items, _level as nat);
            lemma_read_of(layout, args, depth, *within, *under_stats, deep as nat, _level as nat, columns@);
            let reading = lemma_functions_read(layout, args, depth, *under_stats, _level as nat, columns@, fields, _most as nat);
            let inner = stats_of(of);
            let said = said_of(columns@);
            let t = flow.shape(query);
            assert(t.cols == flow.cols.layout());
            assert(flow.cols.kept().1 =~= Seq::empty());
            assert(t.by == flow::ways::by_keys(Seq::empty(), false));
            assert forall|g: Ground, row: Record|
                (forall|c: Text| #[trigger] of_a_count(columns@, c) ==> !(value_at(row, column_of(c)) is Missing))
                    implies #[trigger] (t.also)(g, row) by {
                assert forall|c: Text| #[trigger] flow.cols.kept().0.contains(c) implies !(value_at(
                    row,
                    column_of(c),
                ) is Missing) by {
                    assert(of_a_count(columns@, c));
                }
            }
            assert forall|f: int| 0 <= f < fields.len() implies (#[trigger] fields[f]).len() > 0
                && fields[f] != aggregates::count_as() && !made_names.contains(fields[f]) by {
                assert(fields[f] == names@[f]@);
            }
            lemma_functions_answer(layout, _level as nat, items, columns@, fields, t);
            let grouped_names = Seq::new(columns@.len(), |k: int| grouped_as(columns@[k], scratch@));
            let grouped_saids = Seq::new(columns@.len(), |k: int| grouped_said(columns@[k]));
            assert forall|j: int| 0 <= j < listed.len() implies says_in(
                plans,
                s,
                #[trigger] listed[j],
                column_of(grouped_names[j]),
                grouped_saids[j],
            ) by {
                assert(listed[j] == functions[j].formal());
            }
            assert forall|f: int| 0 <= f < fields.len() implies (#[trigger] keyed[f]).0@ == column_of(
                fields[f],
            ) && flow::worth_there(plans, s.query, s.cols, keyed[f].1, text_said(fields[f])) by {
                assert(fields[f] == names@[f]@);
            }
            let behind = flow::behind(was.said@, alone(reading));
            if let Some(c) = collected {
                let c = c as int;
                let column = columns@[c];
                assert(grouped_names =~= made_names.update(c, scratch@));
                assert((fields + grouped_names).no_duplicates()) by {
                    let (a, b) = (fields + grouped_names, fields + made_names);
                    assert forall|x: int, y: int|
                        0 <= x < a.len() && 0 <= y < a.len() && x != y implies a[x] != a[y] by {
                        let n = fields.len() as int;
                        assert(b[x] != b[y]);
                        if x == n + c && y < n {
                            assert(fields[y] == names@[y]@);
                        } else if y == n + c && x < n {
                            assert(fields[x] == names@[x]@);
                        } else if x == n + c {
                            assert(a[y] == made_names[y - n]);
                        } else if y == n + c {
                            assert(a[x] == made_names[x - n]);
                        }
                    }
                }
                assert(made_names.contains(made_names[c]));
                lemma_columns_apart(scratch@, made_names[c]);
                assert(gone_g.map_values(|one: String| one@) =~= seq![column_of(scratch@)]);
                if column.of is Sum {
                    let f = match column.of {
                        Function::Sum(f) => f@,
                        _ => Seq::empty(),
                    };
                    assert(worth_of(column) == Worth::Sum(f));
                    assert(said[c] == crate::cql::flow::folds_sum::says_sum(f));
                    assert(grouped_saids[c] == crate::cql::flow::folds_sum::says_summed(f));
                super::sums::lemma_summed_flows(
                    node,
                    placed_g,
                    mapped_g,
                    again_g,
                    dropped_g,
                    under,
                    set_g,
                    gone_g,
                    plans,
                    s,
                    was.said@,
                    t,
                    fields,
                    keyed,
                    listed,
                    grouped_names,
                    grouped_saids,
                    made_names,
                    said,
                    c,
                    scratch@,
                    made_names[c],
                    f,
                    limited,
                    _most,
                    inner,
                    reading,
                );
                } else {
                let (field, separator) = collected_parts(column.of);
                assert(column.name@ == field) by {
                    lemma_columns_named(items, columns@);
                    lemma_latest_names(layout, items, _level as nat, columns@);
                }
                    lemma_columns_apart(scratch@, field);
                lemma_collected_flows(
                    node,
                    placed_g,
                    mapped_g,
                    again_g,
                    dropped_g,
                    under,
                    set_g,
                    gone_g,
                    plans,
                    s,
                    was.said@,
                    t,
                    fields,
                    keyed,
                    listed,
                    grouped_names,
                    grouped_saids,
                    made_names,
                    said,
                    c,
                    scratch@,
                    field,
                    separator,
                    limited,
                    _most,
                    inner,
                    reading,
                );
                }
                lemma_as_flows(flow.plan.formal(), dropped_g, plans, t, behind);
            } else {
                assert(grouped_names =~= made_names);
                assert(grouped_saids =~= said);
            lemma_general_flows(
                node,
                under,
                plans,
                s,
                was.said@,
                t,
                fields,
                keyed,
                listed,
                made_names,
                said,
                limited,
                _most,
                inner,
                reading,
            );
                lemma_as_flows(flow.plan.formal(), node, plans, t, behind);
            }
            flow.said@ = behind;
            lemma_behind_closed(was.said@, alone(reading));
            assert(flow.told(query, plans));
            assert(staged(*flow));
            assert(aggregate_means(query, layout, *call, depth, alone(reading), flow.cols.layout())) by {
                reveal_strlit("appendAggregation");
                reveal_strlit("groupBy");
                assert("groupBy"@[0] == 'g' && "appendAggregation"@[0] == 'a');
            }
            assert(flow.may() == flow::behind(was.may(), alone(reading)));
        }
        true
    }
}
