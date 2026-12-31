//! `function=count()` and `function=[count()]` of a `groupBy()`: the default function written
//! out, so the node is the one that `groups` makes without it.
//!
//! The meaning reads a `function=` as a list of functions (functions-stats), and of a list of
//! one it allows the rows of that function: what the default may give, this may give too.
use opentide_cql::reading::{Arg, Given, Kind};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::groups::counting;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{DEPTH, args_of, argument, items_of};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::aggregates::{self, Function};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::aggregates::{
    Reading, as_function, called_reading, columns_of, count_read, function_read, item_reading,
    list_reading,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Asked, Events};
use super::super::written::items_in;

/// Whether an argument is `count()`, or `[count()]`.
#[verus_spec(r =>
    ensures
        r == counts_only(*arg),
)]
pub(super) fn writes_count(arg: &Arg) -> bool {
    let one = match items_in(arg) {
        Some(items) => {
            if items.len() != 1 {
                return false;
            }
            &items[0]
        }
        None => arg,
    };
    proof! { reveal_strlit("count"); }
    match &one.is {
        Given::Expr(x) => match &x.is {
            Kind::Call(c) => {
                c.name.as_str() == "count" && c.args.is_empty() && !c.stray && !c.negated
            }
            _ => false,
        },
        _ => false,
    }
}

verus! {

/// A `count()` with nothing written in it.
pub open spec fn bare_count(arg: Arg) -> bool {
    arg.is matches Given::Expr(x) && x.is matches Kind::Call(c) && c.name@ == "count"@
        && c.args@.len() == 0 && !c.stray && !c.negated
}

/// A `function=` that is that call and no other.
pub open spec fn counts_only(arg: Arg) -> bool {
    items_of(arg).len() == 1 && bare_count(items_of(arg)[0])
}

/// A reading whose rows may be those of `count()`, under its column.
pub open spec fn counts_as(inner: Reading) -> bool {
    &&& inner.columns == seq![(aggregates::count_as(), true)]
    &&& forall|q: Asked, events: Events, rows: Events|
        aggregates::count(q, events, None, false, aggregates::count_as(), rows) ==> #[trigger] (
        inner.gives)(q, events, rows)
}

/// The default, and the default written out, are read as the count.
pub proof fn lemma_count_function(
    cols: crate::cql::meaning::Layout,
    args: Seq<(Text, Arg)>,
    depth: nat,
)
    requires
        argument(args, "function"@) matches Some(arg) ==> counts_only(arg) && depth < DEPTH,
    ensures
        function_read(cols, args, depth) matches Some(inner) && counts_as(inner),
{
    reveal_strlit("_count");
    let none = Seq::<(Text, Arg)>::empty();
    reveal_strlit("field");
    reveal_strlit("distinct");
    reveal_strlit("as");
    assert(argument(none, "field"@) is None && argument(none, "distinct"@) is None && argument(
        none,
        "as"@,
    ) is None) by {
        reveal_with_fuel(argument, 2);
    }
    let plain = count_read(none, false);
    assert(plain is Some && plain->0.columns == seq![(aggregates::count_as(), true)]) by {
        assert(crate::cql::stages::read::columns::of_parameters(
            none,
            seq!["field"@, "distinct"@, "as"@],
        ));
    }
    let one = plain->0;
    if let Some(arg) = argument(args, "function"@) {
        reveal_with_fuel(called_reading, 2);
        reveal_with_fuel(item_reading, 2);
        let first = items_of(arg)[0];
        assert(bare_count(first));
        if let Given::Expr(x) = first.is {
            if let Kind::Call(call) = x.is {
                assert(args_of(call) =~= none);
                assert(called_reading(cols, call.name@, args_of(call), call.stray, depth + 1)
                    == plain);
            }
        }
        assert(item_reading(cols, first, depth) == plain);
        lemma_list_of_one(cols, items_of(arg), depth, one);
    }
}

/// The columns of a list of one function are its own.
broadcast proof fn lemma_columns_of_one(of: Seq<Reading>)
    requires
        of.len() == 1,
    ensures
        #[trigger] columns_of(of) == of[0].columns,
{
    let each = Seq::new(of.len(), |i: int| of[i].columns);
    assert(each.drop_first() =~= Seq::<Seq<(Text, bool)>>::empty());
    reveal_with_fuel(Seq::flatten, 3);
    assert(of[0].columns + Seq::<(Text, bool)>::empty() =~= of[0].columns);
}

/// A list of one function has the columns of that function, and may give its rows.
pub proof fn lemma_list_of_one(
    cols: crate::cql::meaning::Layout,
    items: Seq<Arg>,
    depth: nat,
    one: Reading,
)
    requires
        items.len() == 1,
        item_reading(cols, items[0], depth) == Some(one),
    ensures
        list_reading(cols, items, depth) matches Some(r) && r.columns == one.columns && forall|
            q: Asked,
            events: Events,
            rows: Events,
        |
            (one.gives)(q, events, rows) ==> #[trigger] (r.gives)(q, events, rows),
{
    broadcast use lemma_columns_of_one;

    let read = Seq::new(items.len(), |i: int| item_reading(cols, items[i], depth));
    assert(read[0] == Some(one));
    reveal_with_fuel(list_reading, 2);
    let r = list_reading(cols, items, depth)->0;
    assert forall|q: Asked, events: Events, rows: Events|
        (one.gives)(q, events, rows) implies #[trigger] (r.gives)(q, events, rows) by {
        assert(aggregates::gives(as_function(q, one), events, rows));
    }
}

/// A function that gives all the rows of another groups to all its rows too.
pub proof fn lemma_group_by_wider(
    q: Asked,
    before: Events,
    fields: Seq<Text>,
    of: Function,
    wider: Function,
    limit: nat,
    after: Events,
)
    requires
        aggregates::group_by(q, before, fields, of, limit, after),
        forall|events: Events, rows: Events| #[trigger] of(events, rows) ==> wider(events, rows),
    ensures
        aggregates::group_by(q, before, fields, wider, limit, after),
{
    if aggregates::no_group_of_none(before, fields, of, after) {
        lemma_per_group_wider(seq![before], seq![aggregates::nothing()], of, wider, after);
    } else {
        let (groups, labels) = choose|groups: Seq<Seq<int>>, labels: Seq<crate::cql::stages::Event>|
         #[trigger]
            aggregates::grouped(before, fields, limit, groups, labels) && aggregates::per_group(
                groups.map_values(|s: Seq<int>| aggregates::at_places(before, s)),
                labels,
                of,
                after,
            );
        lemma_per_group_wider(
            groups.map_values(|s: Seq<int>| aggregates::at_places(before, s)),
            labels,
            of,
            wider,
            after,
        );
        assert(aggregates::grouped(before, fields, limit, groups, labels));
    }
}

/// The same, of the groups.
proof fn lemma_per_group_wider(
    inputs: Seq<Events>,
    labels: Seq<crate::cql::stages::Event>,
    of: Function,
    wider: Function,
    after: Events,
)
    requires
        aggregates::per_group(inputs, labels, of, after),
        forall|events: Events, rows: Events| #[trigger] of(events, rows) ==> wider(events, rows),
    ensures
        aggregates::per_group(inputs, labels, wider, after),
{
    let (given, parts) = choose|given: Seq<Events>, parts: Seq<Events>| #[trigger]
        aggregates::group_rows(inputs, labels, of, given, parts) && after == parts.flatten();
    assert forall|g: int| 0 <= g < inputs.len() implies aggregates::gives(
        wider,
        inputs[g],
        #[trigger] given[g],
    ) && aggregates::labelled(labels[g], given[g], parts[g]) by {
        assert(aggregates::gives(of, inputs[g], given[g]));
    }
    assert(aggregates::group_rows(inputs, labels, wider, given, parts));
}

/// `groupBy()` that counts is what the reading says, whatever way its count is written.
pub proof fn lemma_grouped_reading(inner: Reading, fields: Seq<Text>, most: nat, reading: Reading)
    requires
        counts_as(inner),
        forall|q: Asked, before: Events, after: Events|
            aggregates::group_by(q, before, fields, as_function(q, inner), most, after)
                ==> #[trigger] (reading.gives)(q, before, after),
    ensures
        forall|q: Asked, before: Events, after: Events|
            aggregates::group_by(q, before, fields, counting(q), most, after) ==> #[trigger] (
            reading.gives)(q, before, after),
{
    assert forall|q: Asked, before: Events, after: Events|
        aggregates::group_by(q, before, fields, counting(q), most, after) implies #[trigger] (
    reading.gives)(q, before, after) by {
        assert forall|events: Events, rows: Events| #[trigger]
            counting(q)(events, rows) implies as_function(q, inner)(events, rows) by {
            assert((inner.gives)(q, events, rows));
        }
        lemma_group_by_wider(q, before, fields, counting(q), as_function(q, inner), most, after);
    }
}

} // verus!
