//! `top()` of the values of fields by how many events have them: LogScale counts exactly
//! "up to 0.75* maxMapSize items" and estimates past that (functions-top), so the module
//! counts both ways and shows the number that the page promises for that many values.
//!
//! Verus: pending #5245
use opentide_core::ByteSpan;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::flow::aggregates::groups::{key_values, text_said};
#[cfg(verus_keep_ghost)]
use super::flow::aggregates::top_flows::{at_top, top_node, top_shaped, under_top};
#[cfg(verus_keep_ghost)]
use super::flow::aggregates::top_nodes::{
    counted_row, filter_passes, groups_by, passes_few, shown_count,
};
#[cfg(verus_keep_ghost)]
use super::flow::aggregates::top_nodes::{keeps_most, numbers_groups};
#[cfg(verus_keep_ghost)]
use super::flow::maps::{lemma_replaces, lemma_sets};
#[cfg(verus_keep_ghost)]
use super::flow::{May, Shape, asked, fit, sits, sound, worth_there};
#[cfg(verus_keep_ghost)]
use super::meaning::column_of;
#[cfg(verus_keep_ghost)]
use super::stages::aggregates::top_exact;
use super::{Flow, Lowerer};
use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{
    Agg, Aggregate, Choice, Constant, Frame, Keys, Limit, Op, Order, Plan, Predicate, Term,
};
#[cfg(verus_keep_ghost)]
use crate::made::Reads as _;
#[cfg(verus_keep_ghost)]
use crate::made::lemma_dressed;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{
    aggregate_json, by_whom, is_node, lemma_count, lemma_frame, lemma_keep_says, lemma_order,
    lemma_order_key, lemma_set, lemma_window_says, order_key, says_aggregate, says_order_key,
};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{lemma_aggregate_says, lemma_group_says};
#[cfg(verus_keep_ghost)]
use crate::made::{
    cases_say, compares, constant_says, each_pair, lemma_usual, opens, put_in, says,
};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, each, lemma_dressed_term, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_absent, lemma_there};
use crate::placed;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::rows::within;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_literal_tells, lemma_open_tells, lemma_test_tells, second, tells, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Stop, Table, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::table;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Record;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column, holds, one, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::{env::Scope, json as formal};

#[cfg(verus_keep_ghost)]
use super::flow::aggregates::top_chain::most_first;
#[cfg(verus_keep_ghost)]
use super::flow::folds_count::lemma_counting;
#[cfg(verus_keep_ghost)]
use crate::form::From;
#[cfg(verus_keep_ghost)]
use crate::told::plans::lemma_node;
#[cfg(verus_keep_ghost)]
use crate::told::rows::directions;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_plain_gives};
use crate::words::{Dir, MissingKey, OnEmpty, Place, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;

verus! {

/// "guaranteed to be exact for up to 0.75 * maxMapSize items", 8192 "in live queries"
/// (functions-top).
pub const EXACT: i64 = 6144;

} // verus!

verus! {

/// A predicate read from a test says, of a row that has the number of the groups, whether
/// they are no more than LogScale counts exactly.
pub open spec fn few_at(
    few: formal::Json,
    groups: Text,
    w: World,
    p: means::Predicate,
    here: Scope,
) -> bool {
    says(few, p) && holds(here.row, groups) && value_at(here.row, groups) is Int ==> tells(
        w,
        p,
        here,
        value_at(here.row, groups)->Int_0 <= top_exact(),
    )
}

/// Every predicate read from the test does.
pub open spec fn says_few(few: formal::Json, groups: Text) -> bool {
    forall|w: World, p: means::Predicate, here: Scope| #[trigger] few_at(few, groups, w, p, here)
}

} // verus!

verus! {

/// The node that numbers the groups is read as that.
proof fn lemma_numbering(
    b: formal::Json,
    input: formal::Json,
    order: Order,
    counted: formal::Json,
    keys: Seq<Term>,
    total: Text,
    w: World,
    p: means::Plan,
)
    requires
        says_plan(b, p),
        order.0@.len() == 0,
        keys.len() == 0,
        dressed(counted, aggregate_json(total, Agg::Rows)),
        is_node(
            b,
            "window"@,
            seq![
                ("input"@, input),
                ("partition"@, each(keys)),
                ("order"@, order.formal()),
                ("frame"@, Frame::All.formal()),
                ("aggs"@, formal::Json::List(seq![counted])),
            ],
        ),
    ensures
        numbers_groups(w, p, total),
        says_plan(input, *p->Window_input),
{
    reveal(numbers_groups);
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("partition");
    reveal_strlit("order");
    reveal_strlit("frame");
    reveal_strlit("aggs");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    reveal_strlit("reset");
    reveal_strlit("window");
    let of = seq![
        ("input"@, input),
        ("partition"@, each(keys)),
        ("order"@, order.formal()),
        ("frame"@, Frame::All.formal()),
        ("aggs"@, formal::Json::List(seq![counted])),
    ];
    assert("input"@.len() == 5 && "order"@.len() == 5 && "frame"@.len() == 5);
    assert("input"@[0] == 'i' && "order"@[0] == 'o' && "frame"@[0] == 'f');
    assert("aggs"@.len() == 4 && "partition"@.len() == 9 && "node"@.len() == 4);
    assert("aggs"@[0] == 'a' && "node"@[0] == 'n');
    lemma_node(b, "window"@, of);
    assert(of[0].0 == "input"@ && of[1].0 == "partition"@ && of[2].0 == "order"@ && of[3].0
        == "frame"@ && of[4].0 == "aggs"@);
    assert(get(b, "missing_key"@) is None);
    assert(get(b, "list_key"@) is None);
    assert(get(b, "reset"@) is None);
    lemma_window_says(b, p);
    lemma_frame(Frame::All, p->Window_frame);
    lemma_order(order, p->Window_order);
    let a = p->Window_aggs[0];
    assert(says_aggregate(seq![counted][0], a));
    lemma_counting(counted, total, None, a);
}

/// The node that keeps the groups with the most events is read as that.
proof fn lemma_most(
    b: formal::Json,
    input: formal::Json,
    limit: formal::Json,
    most: u32,
    order: Order,
    count: Text,
    w: World,
    p: means::Plan,
)
    requires
        says_plan(b, p),
        limit == most.formal() || exists|who: From| #[trigger] by_whom(most.formal(), who) == limit,
        order.0@.len() == 1,
        forall|x: means::Term| #[trigger]
            says_term(order.0@[0].0.formal(), x) ==> x == means::Term::Field(count, None),
        order.0@[0].1.formal() == Dir::Desc.formal(),
        order.0@[0].2.formal() == Place::Last.formal(),
        is_node(
            b,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, limit),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, order.formal()),
            ],
        ),
    ensures
        keeps_most(w, p, count, most as nat),
        says_plan(input, *p->Keep_input),
{
    reveal(keeps_most);
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("n");
    reveal_strlit("per");
    reveal_strlit("order");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    reveal_strlit("ties");
    reveal_strlit("past");
    let of = seq![
        ("input"@, input),
        ("n"@, limit),
        ("per"@, formal::Json::List(Seq::empty())),
        ("order"@, order.formal()),
    ];
    lemma_node(b, "keep"@, of);
    assert(of[0].0 == "input"@ && of[1].0 == "n"@ && of[2].0 == "per"@ && of[3].0 == "order"@);
    assert(get(b, "list_key"@) is None);
    assert(get(b, "missing_key"@) is None);
    assert(get(b, "ties"@) is None);
    assert(get(b, "past"@) is None);
    lemma_keep_says(b, p);
    lemma_count(most, p->Keep_n);
    lemma_order(order, p->Keep_order);
    let key = p->Keep_order->Set_0[0];
    assert(says_order_key(order_key(order.0@[0]), key));
    lemma_order_key(order.0@[0], key);
    lemma_set(Dir::Desc, key.dir);
    lemma_set(Place::Last, key.missing);
    assert(directions(w.env, p->Keep_order->Set_0) =~= most_first());
    assert forall|here: Scope|
        holds(here.row, count) && value_at(here.row, count) is Int implies #[trigger] gives(
        w,
        key.by,
        here,
        value_at(here.row, count),
    ) by {
        assert(key.by == means::Term::Field(count, None));
        assert(column(Value::Map(here.row), count) == value_at(here.row, count)) by {
            reveal(opentide_semantics::value::column);
        }
        reveal_with_fuel(one, 2);
        lemma_plain_gives(w, key.by, here, value_at(here.row, count));
    }
}

/// The `group` of `top()`: by the keys, dropping rows with a key missing, with an exact and an
/// estimated count of rows.
pub open spec fn grouped_two(
    w: World,
    p: means::Plan,
    pairs: Seq<(String, Term)>,
    count: Text,
    estimate: Text,
) -> bool {
    p matches means::Plan::Group { names, keys, aggs, max_groups, .. } && {
        &&& names.len() == pairs.len() && keys.terms.len() == pairs.len()
        &&& forall|k: int|
            0 <= k < pairs.len() ==> #[trigger] names[k] == pairs[k].0@ && says_term(
                pairs[k].1.formal(),
                keys.terms[k],
            )
        &&& max_groups is None
        &&& taken(w.env, keys.list) is Whole
        &&& keys.missing matches Some(m) && taken(w.env, m) == MissingKey::Drop
        &&& aggs.len() == 2
        &&& aggs[0].name == count && aggs[1].name == estimate && aggs[0].estimate is None
        &&& forall|k: int|
            0 <= k < 2 ==> (#[trigger] aggs[k]).agg is Count && aggs[k].of is None
                && aggs[k].condition is None && !aggs[k].each && aggs[k].order is None
    }
}

pub open spec fn step_grouped(
    from: formal::Json,
    to: formal::Json,
    pairs: Seq<(String, Term)>,
    count: Text,
    estimate: Text,
) -> bool {
    forall|w: World, p: means::Plan|
        #![trigger says_plan(to, p), taken(w.env, p->Group_keys.list)]
        says_plan(to, p) ==> grouped_two(w, p, pairs, count, estimate) && says_plan(
            from,
            *p->Group_input,
        )
}

pub open spec fn step_numbered(from: formal::Json, to: formal::Json, total: Text) -> bool {
    forall|w: World, p: means::Plan|
        #![trigger says_plan(to, p), numbers_groups(w, p, total)]
        says_plan(to, p) ==> numbers_groups(w, p, total) && says_plan(from, *p->Window_input)
}

pub open spec fn step_most(
    from: formal::Json,
    to: formal::Json,
    count: Text,
    limit: formal::Json,
) -> bool {
    forall|w: World, p: means::Plan, most: u32|
        #![trigger says_plan(to, p), keeps_most(w, p, count, most as nat)]
        (limit == most.formal() || exists|who: From| #[trigger]
            by_whom(most.formal(), who) == limit) && says_plan(to, p) ==> keeps_most(
            w,
            p,
            count,
            most as nat,
        ) && says_plan(from, *p->Keep_input)
}

pub open spec fn step_passed(
    from: formal::Json,
    to: formal::Json,
    count: Text,
    estimate: Text,
    total: Text,
) -> bool {
    forall|w: World, p: means::Plan, at: Scope|
        #![trigger says_plan(to, p), passes_few(w, p, at, count, estimate, total)]
        says_plan(to, p) ==> passes_few(w, p, at, count, estimate, total) && says_plan(
            from,
            *p->Filter_input,
        )
}

/// The `map` that sets the column.
pub open spec fn shows(
    w: World,
    p: means::Plan,
    at: Scope,
    column: Text,
    count: Text,
    estimate: Text,
    total: Text,
) -> bool {
    p matches means::Plan::Map { set, keep, drop, .. } && {
        &&& set.len() == 1 && set[0].0 == column && keep is None
        &&& drop.names.len() == 0 && drop.like.len() == 0
        &&& forall|here: Scope|
            crate::told::rows::within(here, at) && counted_row(count, estimate, total)(here.row)
                ==> #[trigger] gives(
                w,
                set[0].1,
                here,
                shown_count(count, estimate, total)(here.row),
            )
    }
}

pub open spec fn step_shown(
    from: formal::Json,
    to: formal::Json,
    column: Text,
    count: Text,
    estimate: Text,
    total: Text,
) -> bool {
    forall|w: World, p: means::Plan, at: Scope|
        #![trigger says_plan(to, p), shows(w, p, at, column, count, estimate, total)]
        says_plan(to, p) ==> shows(w, p, at, column, count, estimate, total) && says_plan(
            from,
            *p->Map_input,
        )
}

pub open spec fn step_dropped(from: formal::Json, to: formal::Json, gone: Seq<Text>) -> bool {
    forall|p: means::Plan| #[trigger]
        says_plan(to, p) ==> (p matches means::Plan::Map { input, set, keep, drop } && {
            &&& set.len() == 0 && keep is None && drop.like.len() == 0 && drop.names == gone
            &&& says_plan(from, *input)
        })
}

/// What the keys given to `top()` read, and its scratch names.
pub open spec fn top_given(
    names_p: Names,
    s: Shape,
    fields: Seq<Text>,
    pairs: Seq<(String, Term)>,
) -> bool {
    &&& pairs.len() == fields.len()
    &&& forall|f: int|
        0 <= f < fields.len() ==> (#[trigger] pairs[f]).0@ == column_of(fields[f]) && worth_there(
            names_p,
            s.query,
            s.cols,
            pairs[f].1,
            text_said(fields[f]),
        )
}

/// The six nodes are `top_node`.
proof fn lemma_top_node(
    j0: formal::Json,
    j1: formal::Json,
    j2: formal::Json,
    j3: formal::Json,
    j4: formal::Json,
    j5: formal::Json,
    j6: formal::Json,
    names_p: Names,
    s: Shape,
    may: May,
    fields: Seq<Text>,
    pairs: Seq<(String, Term)>,
    column: Text,
    count: Text,
    estimate: Text,
    total: Text,
    limit: formal::Json,
    most: u32,
)
    requires
        step_grouped(j0, j1, pairs, count, estimate),
        step_numbered(j1, j2, total),
        step_most(j2, j3, count, limit),
        step_passed(j3, j4, count, estimate, total),
        step_shown(j4, j5, column, count, estimate, total),
        step_dropped(j5, j6, seq![count, estimate, total]),
        limit == most.formal() || exists|who: From| #[trigger] by_whom(most.formal(), who) == limit,
        top_given(names_p, s, fields, pairs),
    ensures
        top_node(j6, j0, names_p, s, may, fields, column, count, estimate, total, most as nat),
{
    reveal(top_node);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names_p) && #[trigger] says_plan(j6, p) implies says_plan(j0, under_top(p))
        && (#[trigger] table(w, under_top(p), at_top(at)) matches Ok(rows) ==> sits(
        ground(w),
        s,
        may,
        rows,
    ) ==> top_shaped(
        w,
        p,
        at,
        ground(w),
        s,
        fields,
        column,
        count,
        estimate,
        total,
        most as nat,
        rows,
    )) by {
        let shown = *p->Map_input;
        assert(says_plan(j5, shown));
        let at2 = at.part(0).part(0);
        assert(shows(w, shown, at.part(0), column, count, estimate, total));
        let filtered = *shown->Map_input;
        assert(says_plan(j4, filtered));
        assert(passes_few(w, filtered, at2, count, estimate, total));
        let kept = *filtered->Filter_input;
        assert(says_plan(j3, kept));
        assert(keeps_most(w, kept, count, most as nat));
        let window = *kept->Keep_input;
        assert(says_plan(j2, window));
        assert(numbers_groups(w, window, total));
        let group = *window->Window_input;
        assert(says_plan(j1, group));
        let _ = taken(w.env, group->Group_keys.list);
        assert(grouped_two(w, group, pairs, count, estimate));
        assert(says_plan(j0, under_top(p)));
        let gone = seq![count, estimate, total];
        assert forall|c: Text| #[trigger]
            gone.contains(c) <==> c == count || c == estimate || c == total by {
            assert(gone[0] == count && gone[1] == estimate && gone[2] == total);
        }
        if let Ok(rows) = table(w, under_top(p), at_top(at)) {
            if sits(ground(w), s, may, rows) {
                let at5 = at.part(0).part(0).part(0).part(0).part(0);
                lemma_top_groups(w, group, at5, names_p, s, fields, pairs, count, estimate, rows);
            }
        }
    }
}

/// The `group` of `top()` over the rows of its input.
proof fn lemma_top_groups(
    w: World,
    p: means::Plan,
    at: Scope,
    names_p: Names,
    s: Shape,
    fields: Seq<Text>,
    pairs: Seq<(String, Term)>,
    count: Text,
    estimate: Text,
    rows: Table,
)
    requires
        has_plans(w, names_p),
        grouped_two(w, p, pairs, count, estimate),
        top_given(names_p, s, fields, pairs),
        table(w, *p->Group_input, at.part(0)) == Ok::<Table, Stop>(rows),
    ensures
        groups_by(w, p, at, ground(w), s, fields, rows, count, estimate),
{
    reveal(groups_by);
    let g = ground(w);
    let keys = p->Group_keys;
    let names = p->Group_names;
    assert forall|f: int| 0 <= f < fields.len() implies #[trigger] names[f] == column_of(
        fields[f],
    ) by {
        assert(pairs[f].0@ == column_of(fields[f]));
    }
    assert forall|here: Scope, k: int|
        within(here, at) && fit(g, s, here.row) && 0 <= k
            < keys.terms.len() implies #[trigger] gives(
        w,
        keys.terms[k],
        here,
        key_values(g, s, fields, here.row)[k],
    ) by {
        assert(names[k] == pairs[k].0@);
        assert(pairs[k].0@ == column_of(fields[k]));
        assert(sound(g, s.query, s.cols, here.row));
        assert(worth(w, pairs[k].1, here, value_of_key(g, s, fields[k], here.row)));
    }
}

/// The text of a field of a row.
pub open spec fn value_of_key(
    g: Ground,
    s: Shape,
    name: Text,
    row: Record,
) -> opentide_semantics::value::Value {
    text_said(name)(asked(g, s.query, s.cols, row))
}

/// An aggregate that counts rows, with an estimate or without.
proof fn lemma_rows_estimated(
    j: formal::Json,
    mid: formal::Json,
    says: formal::Json,
    column: Text,
    a: means::Aggregate,
)
    requires
        says_aggregate(j, a),
        dressed(j, mid),
        put_in(aggregate_json(column, Agg::Rows), "estimate"@, says, mid),
    ensures
        a.name == column,
        a.agg is Count,
        a.of is None,
        !a.each,
        a.order is None,
        a.condition is None,
{
    reveal_strlit("name");
    reveal_strlit("agg");
    reveal_strlit("of");
    reveal_strlit("where");
    reveal_strlit("elements");
    reveal_strlit("order");
    reveal_strlit("max");
    reveal_strlit("estimate");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    reveal_strlit("count");
    let base = aggregate_json(column, Agg::Rows);
    let all = seq![("name"@, formal::Json::Str(column)), ("agg"@, formal::Json::Str("count"@))];
    assert(base->Object_0 =~= all);
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    assert(get(base, "of"@) is None);
    assert(get(base, "where"@) is None);
    assert(get(base, "elements"@) is None);
    assert(get(base, "order"@) is None);
    assert(get(base, "max"@) is None);
    lemma_aggregate_says(j, a);
    assert(get(j, "name"@) == get(base, "name"@));
    assert(get(j, "agg"@) == get(base, "agg"@));
    assert(get(j, "of"@) == get(base, "of"@));
    assert(get(j, "where"@) == get(base, "where"@));
    assert(get(j, "elements"@) == get(base, "elements"@));
    assert(get(j, "order"@) == get(base, "order"@));
    assert(get(j, "max"@) == get(base, "max"@));
    reveal(form::agg);
}

/// The `group` node of `top()` is read as that.
proof fn lemma_grouping(
    b: formal::Json,
    input: formal::Json,
    pairs: Seq<(String, Term)>,
    counted: formal::Json,
    estimated: formal::Json,
    mid: formal::Json,
    says: formal::Json,
    count: Text,
    estimate: Text,
    w: World,
    p: means::Plan,
)
    requires
        says_plan(b, p),
        dressed(counted, aggregate_json(count, Agg::Rows)),
        put_in(aggregate_json(estimate, Agg::Rows), "estimate"@, says, mid),
        dressed(estimated, mid),
        is_node(
            b,
            "group"@,
            seq![
                ("input"@, input),
                ("keys"@, each_pair(pairs)),
                ("missing_key"@, MissingKey::Drop.formal()),
                ("aggs"@, formal::Json::List(seq![counted, estimated])),
            ],
        ),
    ensures
        grouped_two(w, p, pairs, count, estimate),
        says_plan(input, *p->Group_input),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("keys");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    reveal_strlit("aggs");
    reveal_strlit("max_groups");
    reveal_strlit("past");
    reveal_strlit("on_empty");
    reveal_strlit("group");
    let members = seq![
        ("input"@, input),
        ("keys"@, each_pair(pairs)),
        ("missing_key"@, MissingKey::Drop.formal()),
        ("aggs"@, formal::Json::List(seq![counted, estimated])),
    ];
    lemma_node(b, "group"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "keys"@ && members[2].0 == "missing_key"@
        && members[3].0 == "aggs"@);
    assert(get(b, "list_key"@) is None);
    assert(get(b, "max_groups"@) is None);
    lemma_group_says(b, p);
    if let means::Plan::Group { names, keys, aggs, .. } = p {
        let zipped = names.zip_with(keys.terms);
        let written = each_pair(pairs)->List_0;
        assert(written.len() == pairs.len());
        assert(zipped.len() == pairs.len());
        assert forall|k: int| 0 <= k < pairs.len() implies #[trigger] names[k] == pairs[k].0@
            && says_term(pairs[k].1.formal(), keys.terms[k]) by {
            assert(written[k] == crate::made::pair(pairs[k]));
            assert(zipped[k] == (names[k], keys.terms[k]));
        }
        assert(keys.missing is Some);
        if let Some(c) = keys.missing {
            lemma_set(MissingKey::Drop, c);
        }
        let of = seq![counted, estimated];
        assert(aggs.len() == 2);
        assert(says_aggregate(of[0], aggs[0]));
        assert(says_aggregate(of[1], aggs[1]));
        lemma_counting(counted, count, None, aggs[0]);
        lemma_rows_estimated(estimated, mid, says, estimate, aggs[1]);
    }
}

/// Whole numbers stand in the order of their keys.
proof fn lemma_ordered(a: int, b: int)
    ensures
        a <= b <==> !(opentide_semantics::value::keys(
            opentide_semantics::value::key(opentide_semantics::value::Value::Int(a)),
            opentide_semantics::value::key(opentide_semantics::value::Value::Int(b)),
        ) is After),
{
    let unit = opentide_semantics::value::two_to(1074) as int;
    lemma_unit(1074);
    assert(a <= b <==> a * unit <= b * unit) by (nonlinear_arith)
        requires
            unit > 0,
    ;
    reveal_with_fuel(opentide_semantics::value::key, 1);
    reveal_with_fuel(opentide_semantics::value::keys, 1);
}

/// A power of two is above zero.
proof fn lemma_unit(n: nat)
    ensures
        opentide_semantics::value::two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_unit((n - 1) as nat);
    }
}

/// The test that there are no more groups than LogScale counts exactly.
proof fn lemma_few(
    w: World,
    j: formal::Json,
    test: formal::Json,
    number: formal::Json,
    plain_number: formal::Json,
    most: formal::Json,
    plain_most: formal::Json,
    groups: Text,
    here: Scope,
    p: means::Predicate,
)
    requires
        says(j, p),
        dressed(j, test),
        compares(test, number, Op::Le, formal::Json::List(seq![most]), Truth::False.formal()),
        dressed(number, plain_number),
        forall|x: means::Term| #[trigger]
            says_term(plain_number, x) ==> x == means::Term::Field(groups, None),
        dressed(most, plain_most),
        forall|x: means::Term| #[trigger]
            says_term(plain_most, x) ==> x == means::Term::Const(
                opentide_semantics::value::Value::Int(EXACT as int),
            ),
        holds(here.row, groups),
        value_at(here.row, groups) is Int,
    ensures
        tells(w, p, here, value_at(here.row, groups)->Int_0 <= top_exact()),
{
    lemma_dressed(j, test, p);
    let values = formal::Json::List(seq![most]);
    lemma_usual(test, number, Op::Le, values, Truth::False.formal(), p);
    Truth::False.lemma_reads();
    let t = p->Test_0;
    assert(values->List_0[0] == most);
    assert(says_term(most, t.values[0]));
    lemma_dressed_term(number, plain_number, t.test);
    lemma_dressed_term(most, plain_most, t.values[0]);
    let n = value_at(here.row, groups)->Int_0;
    let v = opentide_semantics::value::Value::Int(n);
    let m = opentide_semantics::value::Value::Int(EXACT as int);
    lemma_field_given(w, t.test, here, groups);
    assert(gives(w, t.values[0], here, m)) by {
        reveal(gives);
        reveal(opentide_semantics::meaning::term);
    }
    let all = seq![m];
    assert forall|i: int| 0 <= i < all.len() implies gives(w, #[trigger] t.values[i], here, all[i])
        && !(all[i] is List) by {}
    lemma_test_tells(w, t, here, v, all);
    reveal_with_fuel(one, 2);
    reveal_with_fuel(opentide_semantics::value::keys, 2);
    lemma_ordered(n, EXACT as int);
    assert(crate::told::meets(w, t, v, m) == (n <= top_exact()));
    assert(opentide_semantics::value::listed(one(v)) =~= seq![v]);
    assert((exists|i: int, k: int|
        0 <= i < opentide_semantics::value::listed(one(v)).len() && 0 <= k < all.len()
            && #[trigger] crate::told::meets(
            w,
            t,
            opentide_semantics::value::listed(one(v))[i],
            all[k],
        )) == (n <= top_exact())) by {
        assert(opentide_semantics::value::listed(one(v))[0] == v && all[0] == m);
    }
}

/// A field that a row has is what its term gives.
proof fn lemma_field_given(w: World, x: means::Term, here: Scope, name: Text)
    requires
        x == means::Term::Field(name, None),
        holds(here.row, name),
        value_at(here.row, name) is Int || value_at(here.row, name) is Real,
    ensures
        gives(w, x, here, value_at(here.row, name)),
{
    assert(column(opentide_semantics::value::Value::Map(here.row), name) == value_at(
        here.row,
        name,
    )) by {
        reveal(opentide_semantics::value::column);
    }
    reveal_with_fuel(one, 2);
    lemma_plain_gives(w, x, here, value_at(here.row, name));
}

/// The filter of `top()` is read as one that passes every row where the groups are few.
proof fn lemma_passing(
    b: formal::Json,
    input: formal::Json,
    meets: formal::Json,
    open: formal::Json,
    why: crate::form::Unknown,
    few: formal::Json,
    any: formal::Json,
    count: Text,
    estimate: Text,
    total: Text,
    w: World,
    p: means::Plan,
    at: Scope,
)
    requires
        says_plan(b, p),
        p matches means::Plan::Filter { input: under, condition } && says_plan(input, *under)
            && says(meets, condition),
        dressed(meets, open),
        forall|q: means::Predicate| #[trigger]
            says(open, q) ==> (q matches means::Predicate::Open(of) && opens(of, why, few, any)),
        says_few(few, total),
        forall|q: means::Predicate| #[trigger]
            says(any, q) ==> q == means::Predicate::Lit(Truth::True),
    ensures
        passes_few(w, p, at, count, estimate, total),
{
    reveal(passes_few);
    let condition = p->Filter_condition;
    lemma_dressed(meets, open, condition);
    let chosen = condition->Open_0;
    let (x, y) = (chosen.candidates->0[0], chosen.candidates->0[1]);
    assert(says(few, x) && says(any, y));
    let other = second(w.env, chosen.id);
    let passes = |r: Record| other || value_at(r, total)->Int_0 <= top_exact();
    assert forall|here: Scope|
        crate::told::rows::within(here, at) && counted_row(count, estimate, total)(
            here.row,
        ) implies #[trigger] tells(w, condition, here, passes(here.row)) by {
        assert(says(few, x));
        assert(few_at(few, total, w, x, here));
        lemma_literal_tells(w, Truth::True, here);
        lemma_open_tells(w, chosen, here, value_at(here.row, total)->Int_0 <= top_exact(), true);
    }
    assert(filter_passes(w, condition, at, count, estimate, total, passes));
}

/// The `map` that sets the column is read as that.
proof fn lemma_showing(
    b: formal::Json,
    input: formal::Json,
    set: Seq<(String, Term)>,
    said: formal::Json,
    choose: formal::Json,
    cases: Seq<(Predicate, Term)>,
    few: formal::Json,
    exact: formal::Json,
    plain_exact: formal::Json,
    otherwise: Term,
    plain_other: formal::Json,
    column: Text,
    count: Text,
    estimate: Text,
    total: Text,
    w: World,
    p: means::Plan,
    at: Scope,
)
    requires
        says_plan(b, p),
        is_node(b, "map"@, seq![("input"@, input), ("set"@, each_pair(set))]),
        set.len() == 1,
        set[0].0@ == column,
        set[0].1.formal() == said,
        dressed(said, choose),
        forall|x: means::Term| #[trigger]
            says_term(choose, x) ==> (x matches means::Term::Choose(ps, other) && cases_say(
                cases,
                ps,
            ) && other is Some && says_term(otherwise.formal(), *other->0)),
        cases.len() == 1,
        cases[0].0.formal() == few,
        cases[0].1.formal() == exact,
        says_few(few, total),
        dressed(exact, plain_exact),
        forall|x: means::Term| #[trigger]
            says_term(plain_exact, x) ==> x == means::Term::Field(count, None),
        dressed(otherwise.formal(), plain_other),
        forall|x: means::Term| #[trigger]
            says_term(plain_other, x) ==> x == means::Term::Field(estimate, None),
    ensures
        shows(w, p, at, column, count, estimate, total),
        says_plan(input, *p->Map_input),
{
    lemma_sets(b, input, set, p);
    let given = p->Map_set;
    assert(given[0].0 == set[0].0@ && says_term(set[0].1.formal(), given[0].1));
    let x = given[0].1;
    lemma_dressed_term(said, choose, x);
    let ps = x->Choose_0;
    let other = x->Choose_1;
    assert(ps.len() == 1);
    assert(says(few, ps[0].0) && says_term(exact, ps[0].1));
    lemma_dressed_term(exact, plain_exact, ps[0].1);
    lemma_dressed_term(otherwise.formal(), plain_other, *other->0);
    assert forall|here: Scope|
        crate::told::rows::within(here, at) && counted_row(count, estimate, total)(
            here.row,
        ) implies #[trigger] gives(w, x, here, shown_count(count, estimate, total)(here.row)) by {
        let small = value_at(here.row, total)->Int_0 <= top_exact();
        let v = shown_count(count, estimate, total)(here.row);
        assert(few_at(few, total, w, ps[0].0, here));
        lemma_field_given(w, ps[0].1, here, count);
        lemma_field_given(w, *other->0, here, estimate);
        crate::told::algebra::lemma_choose_gives(
            w,
            ps,
            other,
            here,
            if small {
                0
            } else {
                1
            },
            seq![small],
            v,
        );
    }
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// The `window` of `top()`: the row of each group gets the number of the groups.
    #[verus_spec(
        ensures
            forall|w: World, p: means::Plan|
                #![trigger says_plan(final(flow).plan.formal(), p), numbers_groups(w, p, total@)]
                says_plan(final(flow).plan.formal(), p) ==> numbers_groups(w, p, total@)
                    && says_plan(old(flow).plan.formal(), *p->Window_input),
    )]
    pub(super) fn top_numbered(&self, flow: &mut Flow, at: ByteSpan, total: &str) {
        let numbered = Aggregate::new(total, Agg::Rows).at(self.s.place(at), self.s.via());
        proof_decl! { let ghost counted = numbered.formal(); }
        let aggs = vec![numbered];
        proof_decl! { let ghost listed = aggs@; }
        let keys: Keys<Term> = Keys::None;
        proof_decl! { let ghost given = keys.of(); }
        let order = Order(Vec::new());
        proof_decl! { let ghost by = order; }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost under = input.formal(); }
        let window = input.window(keys, order, Frame::All, aggs);
        proof_decl! { let ghost node = window.formal(); }
        flow.plan = placed::plan(&self.s, window, at);
        proof! {
            assert(each(listed) == formal::Json::List(seq![counted])) by {
                assert(each(listed)->List_0 =~= seq![counted]);
            }
            assert(seq![("input"@, under), ("partition"@, each(given))]
                + Seq::<(Text, formal::Json)>::empty() + seq![("order"@, by.formal())]
                + seq![("frame"@, Frame::All.formal())] + seq![("aggs"@, each(listed))] =~= seq![
                ("input"@, under),
                ("partition"@, each(given)),
                ("order"@, by.formal()),
                ("frame"@, Frame::All.formal()),
                ("aggs"@, formal::Json::List(seq![counted])),
            ]);
            assert forall|w: World, p: means::Plan|
                #![trigger says_plan(flow.plan.formal(), p), numbers_groups(w, p, total@)]
                says_plan(flow.plan.formal(), p) implies numbers_groups(w, p, total@) && says_plan(
                old(flow).plan.formal(),
                *p->Window_input,
            ) by {
                lemma_numbering(node, under, by, counted, given, total@, w, p);
            }
        }
    }

    /// The `keep` of `top()`: the first `limit` groups by their exact counts.
    #[verus_spec(
        ensures
            forall|w: World, p: means::Plan, most: u32| #![trigger says_plan(final(flow).plan.formal(), p), keeps_most(w, p, count@, most as nat)]
                (limit.formal() == most.formal() || exists|who: From| #[trigger]
                    by_whom(most.formal(), who) == limit.formal())
                    && says_plan(final(flow).plan.formal(), p) ==> keeps_most(w, p, count@, most as nat)
                    && says_plan(old(flow).plan.formal(), *p->Keep_input),
    )]
    pub(super) fn top_most(&self, flow: &mut Flow, at: ByteSpan, count: &str, limit: Limit<u32>) {
        let field = Term::field(count, None);
        proof_decl! { let ghost written = field.formal(); }
        let greatest = field.at(self.s.place(at), self.s.via());
        proof_decl! { let ghost by = greatest.formal(); }
        let order = Order(vec![(
            greatest,
            Choice::of(Dir::Desc),
            Choice::of(Place::Last),
        )]);
        proof_decl! { let ghost (key, said) = (order, limit.formal()); }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost under = input.formal(); }
        let kept = input.keep(limit, Keys::None, order);
        proof_decl! { let ghost node = kept.formal(); }
        flow.plan = placed::plan(&self.s, kept, at);
        proof! {
            let given: Keys<Term> = Keys::None;
            assert(given.of() =~= Seq::<Term>::empty());
            assert(each(Seq::<Term>::empty())->List_0 =~= Seq::empty());
            assert(seq![("input"@, under), ("n"@, said), ("per"@, each(given.of()))]
                + Seq::<(Text, formal::Json)>::empty() + seq![("order"@, key.formal())] =~= seq![
                ("input"@, under),
                ("n"@, said),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, key.formal()),
            ]);
            assert forall|x: means::Term| #[trigger] says_term(by, x) implies x
                == means::Term::Field(count@, None) by {
                lemma_dressed_term(by, written, x);
            }
            assert forall|w: World, p: means::Plan, most: u32|
                #![trigger says_plan(flow.plan.formal(), p), keeps_most(w, p, count@, most as nat)]
                (said == most.formal() || exists|who: From| #[trigger]
                    by_whom(most.formal(), who) == said)
                    && says_plan(flow.plan.formal(), p) implies keeps_most(w, p, count@, most as nat)
                && says_plan(old(flow).plan.formal(), *p->Keep_input) by {
                lemma_most(node, under, said, most, key, count@, w, p);
            }
        }
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// The `group` of `top()`: by the keys, with an exact and an estimated count of rows.
    #[verus_spec(
        requires
            pairs@.len() > 0,
        ensures
            step_grouped(old(flow).plan.formal(), final(flow).plan.formal(), pairs@, count@, estimate@),
    )]
    fn top_grouped(
        &self,
        flow: &mut Flow,
        at: ByteSpan,
        pairs: Vec<(String, Term)>,
        count: &str,
        estimate: &str,
    ) {
        let counted = Aggregate::new(count, Agg::Rows).at(self.s.place(at), self.s.via());
        proof_decl! { let ghost first = counted.formal(); }
        let estimated = Aggregate::new(estimate, Agg::Rows).estimate(None);
        proof_decl! { let ghost mid = estimated.formal(); }
        let estimated = estimated.at(self.s.place(at), self.s.via());
        proof_decl! { let ghost second = estimated.formal(); }
        let aggs = vec![counted, estimated];
        proof_decl! {
            let ghost listed = aggs@;
            let ghost given = pairs@;
        }
        let keys = Keys::by(pairs, MissingKey::Drop);
        proof_decl! { let ghost by = keys; }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost under = input.formal(); }
        let group = input.group(keys, aggs, OnEmpty::None);
        proof_decl! { let ghost node = group.formal(); }
        flow.plan = placed::plan(&self.s, group, at);
        proof! {
            MissingKey::Drop.lemma_reads();
            assert(each(listed) == formal::Json::List(seq![first, second])) by {
                assert(each(listed)->List_0 =~= seq![first, second]);
            }
            assert(by.of() == given);
            assert(by.options() =~= seq![("missing_key"@, MissingKey::Drop.formal())]);
            assert(!(by is None));
            assert(seq![("input"@, under), ("keys"@, each_pair(by.of()))] + by.options() + seq![
                ("aggs"@, each(listed)),
            ] + Seq::<(Text, formal::Json)>::empty() =~= seq![
                ("input"@, under),
                ("keys"@, each_pair(given)),
                ("missing_key"@, MissingKey::Drop.formal()),
                ("aggs"@, formal::Json::List(seq![first, second])),
            ]);
            assert forall|w: World, p: means::Plan|
                #![trigger says_plan(flow.plan.formal(), p), taken(w.env, p->Group_keys.list)]
                says_plan(flow.plan.formal(), p) implies grouped_two(w, p, given, count@, estimate@)
                && says_plan(old(flow).plan.formal(), *p->Group_input) by {
                lemma_grouping(
                    node,
                    under,
                    given,
                    first,
                    second,
                    mid,
                    formal::Json::Object(Seq::empty()),
                    count@,
                    estimate@,
                    w,
                    p,
                );
            }
        }
    }

    /// That there are no more values than LogScale counts exactly.
    #[verus_spec(r =>
        ensures
            says_few(r.formal(), groups@),
    )]
    fn few(&self, groups: &str, at: ByteSpan) -> Predicate {
        let number = Term::field(groups, None);
        proof_decl! { let ghost plain_number = number.formal(); }
        let number = number.at(self.s.place(at), self.s.via());
        proof_decl! { let ghost numbered = number.formal(); }
        let most = Term::constant(Constant::Int(EXACT));
        proof_decl! { let ghost plain_most = most.formal(); }
        let most = most.at(self.s.place(at), self.s.via());
        proof_decl! { let ghost most_g = most.formal(); }
        let values = vec![most];
        proof_decl! { let ghost listed = values@; }
        let test = Predicate::test(number, Op::Le, values, Truth::False);
        proof_decl! { let ghost test_g = test.formal(); }
        let placed = test.at(self.s.place(at), self.s.via());
        proof! {
            Truth::False.lemma_reads();
            assert(each(listed) == formal::Json::List(seq![most_g])) by {
                assert(each(listed)->List_0 =~= seq![most_g]);
            }
            assert forall|x: means::Term| #[trigger] says_term(plain_most, x) implies x
                == means::Term::Const(opentide_semantics::value::Value::Int(EXACT as int)) by {
                assert(constant_says(
                    (formal::Json::Int(EXACT as int), None),
                    x->Const_0,
                ));
            }
            assert forall|w: World, p: means::Predicate, here: Scope| #[trigger]
                few_at(placed.formal(), groups@, w, p, here) by {
                if says(placed.formal(), p) && holds(here.row, groups@) && value_at(here.row, groups@) is Int {
                lemma_few(w, placed.formal(), test_g, numbered, plain_number, most_g, plain_most, groups@, here, p);
                }
            }
        }
        placed
    }

    /// The filter of `top()`.
    #[verus_spec(
        ensures
            step_passed(old(flow).plan.formal(), final(flow).plan.formal(), count@, estimate@, total@),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "its proof names the other scratch columns")
    )]
    fn top_passed(&self, flow: &mut Flow, at: ByteSpan, count: &str, estimate: &str, total: &str) {
        let few = self.few(total, at);
        proof_decl! { let ghost few_g = few.formal(); }
        let any = Predicate::literal(Truth::True);
        proof_decl! { let ghost any_plain = any.formal(); }
        let any = any.at(self.s.place(at), self.s.via());
        proof_decl! { let ghost any_g = any.formal(); }
        let why = self.profile.unknown("top_shown");
        let open = Predicate::open(&why, few, any);
        proof_decl! { let ghost open_g = open.formal(); }
        let shown = open.at(self.s.place(at), self.s.via());
        proof_decl! { let ghost meets = shown.formal(); }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost under = input.formal(); }
        let filtered = input.filter(shown);
        proof_decl! { let ghost node = filtered.formal(); }
        flow.plan = placed::plan(&self.s, filtered, at);
        proof! {
            assert forall|w: World, p: means::Plan, here: Scope|
                #![trigger says_plan(flow.plan.formal(), p), passes_few(w, p, here, count@, estimate@, total@)]
                says_plan(flow.plan.formal(), p) implies passes_few(w, p, here, count@, estimate@, total@)
                && says_plan(old(flow).plan.formal(), *p->Filter_input) by {
                assert(says_plan(node, p));
                assert forall|q: means::Predicate| #[trigger] says(any_g, q) implies q
                    == means::Predicate::Lit(Truth::True) by {
                    lemma_dressed(any_g, any_plain, q);
                }
                lemma_passing(
                    node,
                    under,
                    meets,
                    open_g,
                    why,
                    few_g,
                    any_g,
                    count@,
                    estimate@,
                    total@,
                    w,
                    p,
                    here,
                );
            }
        }
    }

    /// The `map` of `top()` that sets the column.
    #[verus_spec(
        ensures
            step_shown(old(flow).plan.formal(), final(flow).plan.formal(), crate::cql::meaning::column_of(column@), count@, estimate@, total@),
    )]
    fn top_shown(
        &self,
        flow: &mut Flow,
        at: ByteSpan,
        column: &str,
        count: &str,
        estimate: &str,
        total: &str,
    ) {
        let few = self.few(total, at);
        proof_decl! { let ghost few_g = few.formal(); }
        let exact = Term::field(count, None);
        proof_decl! { let ghost plain_exact = exact.formal(); }
        let exact = exact.at(self.s.place(at), self.s.via());
        proof_decl! { let ghost exact_g = exact.formal(); }
        let other = Term::field(estimate, None);
        proof_decl! { let ghost plain_other = other.formal(); }
        let other = other.at(self.s.place(at), self.s.via());
        proof_decl! { let ghost other_g = other; }
        let cases = vec![(few, exact)];
        proof_decl! { let ghost cases_g = cases@; }
        let said = Term::choose(cases, Some(other));
        proof_decl! { let ghost choose_g = said.formal(); }
        let said = said.at(self.s.place(at), self.s.via());
        proof_decl! { let ghost said_g = said.formal(); }
        let set = vec![(stored(column), said)];
        proof_decl! { let ghost set_g = set@; }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost under = input.formal(); }
        let mapped = input.map(set);
        proof_decl! { let ghost node = mapped.formal(); }
        flow.plan = placed::plan(&self.s, mapped, at);
        proof! {
            assert forall|w: World, p: means::Plan, here: Scope|
                #![trigger says_plan(flow.plan.formal(), p), shows(w, p, here, column_of(column@), count@, estimate@, total@)]
                says_plan(flow.plan.formal(), p) implies shows(w, p, here, column_of(column@), count@, estimate@, total@)
                && says_plan(old(flow).plan.formal(), *p->Map_input) by {
                assert(says_plan(node, p));
                lemma_showing(
                    node,
                    under,
                    set_g,
                    said_g,
                    choose_g,
                    cases_g,
                    few_g,
                    exact_g,
                    plain_exact,
                    other_g,
                    plain_other,
                    column_of(column@),
                    count@,
                    estimate@,
                    total@,
                    w,
                    p,
                    here,
                );
            }
        }
    }

    /// The `map` of `top()` that drops the scratch columns.
    #[verus_spec(
        ensures
            step_dropped(old(flow).plan.formal(), final(flow).plan.formal(), seq![count@, estimate@, total@]),
    )]
    fn top_dropped(&self, flow: &mut Flow, at: ByteSpan, count: &str, estimate: &str, total: &str) {
        let gone = vec![count.to_owned(), estimate.to_owned(), total.to_owned()];
        proof_decl! { let ghost gone_g = gone@; }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost under = input.formal(); }
        let dropped = input.without(gone);
        proof_decl! { let ghost node = dropped.formal(); }
        flow.plan = placed::plan(&self.s, dropped, at);
        proof! {
            assert(gone_g.map_values(|one: String| one@) =~= seq![count@, estimate@, total@]);
            assert forall|p: means::Plan| #[trigger] says_plan(flow.plan.formal(), p) implies (
            p matches means::Plan::Map { input, set, keep, drop } && {
                &&& set.len() == 0 && keep is None && drop.like.len() == 0 && drop.names == seq![count@, estimate@, total@]
                &&& says_plan(old(flow).plan.formal(), *input)
            }) by {
                assert(says_plan(node, p));
                assert(each_pair(Seq::<(String, Term)>::empty())->List_0 =~= Seq::empty());
                lemma_replaces(node, under, Seq::<(String, Term)>::empty(), gone_g, p);
            }
        }
    }

    /// The rows of `top()` without `rest`, `sum` and `max`: the groups of `pairs`, those
    /// with the most events first, at most `limit`, each with its count under `column`.
    /// `count`, `estimate` and `groups` name scratch columns.
    #[verus_spec(
        requires
            pairs@.len() > 0,
        ensures
            forall|names_p: Names, s: Shape, may: May, fields: Seq<Text>, most: u32|
                #![trigger top_node(final(flow).plan.formal(), old(flow).plan.formal(), names_p, s, may, fields, crate::cql::meaning::column_of(column@), count@, estimate@, groups@, most as nat)]
                (limit.formal() == most.formal() || exists|who: From| #[trigger]
                    by_whom(most.formal(), who) == limit.formal())
                    && top_given(names_p, s, fields, pairs@)
                    ==> top_node(final(flow).plan.formal(), old(flow).plan.formal(), names_p, s, may, fields, crate::cql::meaning::column_of(column@), count@, estimate@, groups@, most as nat),
    )]
    #[expect(
        clippy::too_many_arguments,
        reason = "the names of the scratch columns are the caller's"
    )]
    pub(in crate::cql) fn top_counted(
        &self,
        flow: &mut Flow,
        at: ByteSpan,
        pairs: Vec<(String, Term)>,
        column: &str,
        limit: Limit<u32>,
        count: &str,
        estimate: &str,
        groups: &str,
    ) {
        proof_decl! {
            let ghost given = pairs@;
            let ghost most_said = limit.formal();
            let ghost j0 = flow.plan.formal();
        }
        self.top_grouped(flow, at, pairs, count, estimate);
        proof_decl! { let ghost j1 = flow.plan.formal(); }
        self.top_numbered(flow, at, groups);
        proof_decl! { let ghost j2 = flow.plan.formal(); }
        self.top_most(flow, at, count, limit);
        proof_decl! { let ghost j3 = flow.plan.formal(); }
        self.top_passed(flow, at, count, estimate, groups);
        proof_decl! { let ghost j4 = flow.plan.formal(); }
        self.top_shown(flow, at, column, count, estimate, groups);
        proof_decl! { let ghost j5 = flow.plan.formal(); }
        self.top_dropped(flow, at, count, estimate, groups);
        proof! {
            let j6 = flow.plan.formal();
            assert(step_numbered(j1, j2, groups@));
            assert(step_most(j2, j3, count@, most_said));
            assert forall|names_p: Names, s: Shape, may: May, fields: Seq<Text>, most: u32|
                #![trigger top_node(j6, j0, names_p, s, may, fields, column_of(column@), count@, estimate@, groups@, most as nat)]
                (most_said == most.formal() || exists|who: From| #[trigger]
                    by_whom(most.formal(), who) == most_said)
                    && top_given(names_p, s, fields, given)
                    implies top_node(j6, j0, names_p, s, may, fields, column_of(column@), count@, estimate@, groups@, most as nat) by {
                lemma_top_node(j0, j1, j2, j3, j4, j5, j6, names_p, s, may, fields, given,
                    column_of(column@), count@, estimate@, groups@, most_said, most);
            }
        }
    }
}
