//! What a table grouped by some fields says of the table before it.
//!
//! What is proved: where a node reads each key, and the field of each aggregate that goes by
//! texts, as [`texts_read`] has them, its rows in the order of their keys are what Splunk gives of
//! every table that is allowed before it ([`lemma_groups_flow`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Table as Tuples, is_order, taken};
use opentide_semantics::function::present;
use opentide_semantics::json::as_text;
use opentide_semantics::keys::Group;
use opentide_semantics::meaning::{World, table as gives_table};
use opentide_semantics::module as means;
use opentide_semantics::number::{Operation, arithmetic};
use opentide_semantics::value::{Key, Record, Text, Value, column as column_at, listed, one};
use opentide_semantics::words::{Dir, ListKey, MissingKey, OnEmpty, Place};
use vstd::prelude::*;

use super::Lowering;
use super::cells::{cell, is_plain_row, lemma_one_twice, lemma_reads_itself};
use super::counted_amounts::{amounts_of, lemma_amounts};
#[cfg(verus_keep_ghost)]
use super::counted_amounts::{lemma_numbers, numbers_of_kind, small_numbers};
use super::counted_ends::{as_ended, by_time, first_of, reads_ends, spot};
use super::counted_lists::{
    as_listing, is_listed, lemma_list_told, lemma_ties_alike, lists_settled, lists_so,
};
use super::counted_range::{
    doubles, end_given, is_ranged, lemma_end, lemma_ranges, lemma_read_doubles, low_name, ranges,
};
use super::counted_rows::{
    a_text, all_textual, is_texts, lemma_arranged_bag, lemma_ways_texts, rows_in_turn, textual,
};
use super::counted_said::{
    adds, asks_so, asks_told, columns_of, counts_always, grouped_cols, is_raw, is_said, is_timed,
    is_told, key_texts, keyed_groups, lemma_ask_told, lemma_out_row, lemma_read_amounts, may_read,
    may_read_one, most_values, reads_amounts, reads_items, rows_at, texts_found, told_groups, well,
};
#[cfg(verus_keep_ghost)]
use super::counted_said::{lemma_present_add, reads_shares};
use super::counted_shares::{as_share, few_enough, is_shared, lemma_share, share_given};
use super::counted_spreads::as_spread;
#[cfg(verus_keep_ghost)]
use super::counted_sums::lemma_numbers_add;
use super::counted_sums::{are_bare, are_unclocked};
use super::counted_table::{
    all_ready, are_out, few_texts, groups_so, has_said, is_row_of_group, key_values, lemma_grouped,
    lemma_row_of_group, rows_textual, turned_told, upwards,
};
use super::counted_tests::{
    Source, holds_of, is_told_test, lemma_reached_bag, row_reached, rows_reached,
};
use super::counted_turns::{
    as_turned, by_order, by_turn, in_turn, is_ordered, is_turned, last_of, lemma_turn_order,
    lemma_turned_told, reads_last_of, runs_so, turns_known,
};
use super::expression::texted::{in_order, per_each, text_at};
use super::expression::{as_splunk_holds, as_tested, asked as is_asked, test_said, told_truth};
use super::flows::{
    as_told, asks_of, cols_of, flow_in, flowing, flows, is_among, is_row, keys_known, lemma_a_flow,
    lemma_among, lemma_asked, lemma_estimates, may_run, names, names_field, order_known,
    ways as ways_run,
};
use super::held::{Whole, is_flat};
use super::meaning::stages::rows::{at as at_name, field_of};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::unblanked;
use super::meaning::stages::statistics::{
    Asked, Function, How, Of, cells_of, grouped, held_in, members, names_of, numbers_in, read_of,
    texts_in, values_of,
};
use super::meaning::stages::{Flow, Searched, on_row};
use super::meaning::{self, Layout, On, can_hold, column_of, known_of, place_of};
use super::pins::{field_json, is_held, lemma_field_json};
use super::renamed::lemma_known_held;
use super::table::{Column, Kind, Running, Table, reads};
use crate::form::Term;
use crate::form::Value as _;
use crate::made::{says_plan, says_term};
use crate::told::plans::{Ground, ground, has_plans, lemma_table_of, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::repeated::{all_in, read_of as read_by};
use crate::told::repeated::{
    all_single, by_value, each_told_at, group_turn, is_group_row, is_group_table,
    lemma_repeated_group, pieces, ways,
};
use crate::told::rows::{is_sorted, within};
use crate::told::{gives, worth};

verus! {

// ---- What is read of a field
/// The texts of a field, each value's: a time is its seconds.
pub(in crate::spl) open spec fn texts_read(kind: Kind, v: Value) -> Value {
    if kind is Str {
        v
    } else {
        per_each(true, as_tested(kind, v), |s: Text| Value::Str(s))
    }
}

/// Whether a term reads the texts of a field.
pub(in crate::spl) open spec fn reads_texts(
    me: Lowering,
    from: Table,
    name: Text,
    t: Term,
) -> bool {
    let kind = known_of(cols_of(from), name).kind;
    me.elements() == Map::<Text, Text>::empty() ==> forall|on: On, w: World, at: Scope| #[trigger]
        me.fits(from, on, w, at) && in_order(as_tested(kind, meaning::field(on, name))) ==> worth(
            w,
            t,
            at,
            texts_read(kind, meaning::field(on, name)),
        )
}

/// Whether it reads the field as it is.
pub(in crate::spl) open spec fn reads_field(
    me: Lowering,
    from: Table,
    name: Text,
    t: Term,
) -> bool {
    me.elements() == Map::<Text, Text>::empty() ==> forall|on: On, w: World, at: Scope| #[trigger]
        me.fits(from, on, w, at) ==> worth(w, t, at, meaning::field(on, name))
}

/// Whether it reads the numbers of the field: a text without the blanks around it.
pub(in crate::spl) open spec fn reads_numbers(
    me: Lowering,
    from: Table,
    name: Text,
    t: Term,
) -> bool {
    let known = known_of(cols_of(from), name);
    me.elements() == Map::<Text, Text>::empty() ==> forall|on: On, w: World, at: Scope| #[trigger]
        me.fits(from, on, w, at) && is_held(known, meaning::field(on, name)) ==> worth(
            w,
            t,
            at,
            amounts_of(known.kind, meaning::field(on, name)),
        )
}

/// Whether it reads the numbers of the field, each as a double.
pub(in crate::spl) open spec fn reads_doubles(
    me: Lowering,
    from: Table,
    name: Text,
    t: Term,
) -> bool {
    let known = known_of(cols_of(from), name);
    me.elements() == Map::<Text, Text>::empty() ==> forall|on: On, w: World, at: Scope| #[trigger]
        me.fits(from, on, w, at) && is_held(known, meaning::field(on, name)) ==> worth(
            w,
            t,
            at,
            doubles(known.kind, meaning::field(on, name)),
        )
}

/// Whether it reads the numbers that a percentile reads of the field.
pub(in crate::spl) open spec fn reads_numbered(
    me: Lowering,
    from: Table,
    name: Text,
    t: Term,
) -> bool {
    let known = known_of(cols_of(from), name);
    me.elements() == Map::<Text, Text>::empty() ==> forall|on: On, w: World, at: Scope| #[trigger]
        me.fits(from, on, w, at) && is_held(known, meaning::field(on, name)) ==> worth(
            w,
            t,
            at,
            numbers_of_kind(known.kind, meaning::field(on, name)),
        )
}

/// Whether it reads the first value of the field.
pub(in crate::spl) open spec fn reads_first(
    me: Lowering,
    from: Table,
    name: Text,
    t: Term,
) -> bool {
    me.elements() == Map::<Text, Text>::empty() ==> forall|on: On, w: World, at: Scope| #[trigger]
        me.fits(from, on, w, at) && is_held(known_of(cols_of(from), name), meaning::field(on, name))
            ==> worth(w, t, at, first_of(meaning::field(on, name)))
}

/// Whether a term has the value of a field as it is tested: a time is its seconds.
pub(in crate::spl) open spec fn reads_plain(
    me: Lowering,
    from: Table,
    name: Text,
    t: Term,
) -> bool {
    me.elements() == Map::<Text, Text>::empty() ==> forall|on: On, w: World, at: Scope| #[trigger]
        me.fits(from, on, w, at) ==> worth(
            w,
            t,
            at,
            as_tested(known_of(cols_of(from), name).kind, meaning::field(on, name)),
        )
}

/// Whether a term has the last value of a field.
pub(in crate::spl) open spec fn reads_last(me: Lowering, from: Table, name: Text, t: Term) -> bool {
    me.elements() == Map::<Text, Text>::empty() ==> forall|on: On, w: World, at: Scope| #[trigger]
        me.fits(from, on, w, at) && is_held(known_of(cols_of(from), name), meaning::field(on, name))
            ==> worth(w, t, at, last_of(meaning::field(on, name)))
}

/// One value of a field and its text.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_one_text_read(kind: Kind, x: Value)
    requires
        meaning::is_of(kind, x),
        !(x is List) && !(x is Map) && !(x is Missing) && !(x is Bool) && !(x is Duration),
    ensures
        meaning::terms::text_of(x) is Some,
        !(kind is Str) ==> meaning::terms::text_of(x) == Some(text_at(as_tested(kind, x))),
        kind is Str ==> x is Str && meaning::terms::text_of(x) == Some(x->Str_0),
        !(as_tested(kind, x) is List) && !(as_tested(kind, x) is Missing) && !(as_tested(
            kind,
            x,
        ) is Map) && !(as_tested(kind, x) is Time),
        !(as_tested(kind, x) is Bool) && !(as_tested(kind, x) is Duration),
{
    let y = as_tested(kind, x);
    if x is Time {
        super::compared::lemma_has_seconds(x);
    }
    assert(y == meaning::plain(x));
    assert(one(y) == y);
}

/// Nothing is there of what is missing.
proof fn lemma_none_there()
    ensures
        present(pieces(true, Value::Missing)) == Seq::<Value>::empty(),
        texts_in(Seq::empty()) == Seq::<Text>::empty(),
{
    let there = |x: Value| !(x is Missing);
    assert(pieces(true, Value::Missing) =~= seq![Value::Missing]);
    let one = seq![Value::Missing];
    assert(one.drop_last() =~= Seq::empty());
    reveal_with_fuel(Seq::filter, 2);
    assert(one.filter(there) =~= Seq::empty());
    assert(present(one) =~= Seq::empty());
    assert(texts_in(Seq::empty()) =~= Seq::empty());
}

/// Whether a value is a text or several, those of some values.
pub(in crate::spl) open spec fn is_each_text(items: Seq<Value>, u: Value) -> bool {
    &&& u is Str || u is List
    &&& listed(u).len() == items.len()
    &&& forall|i: int|
        0 <= i < items.len() ==> meaning::terms::text_of(#[trigger] items[i]) is Some && listed(
            u,
        )[i] == Value::Str(meaning::terms::text_of(items[i])->0)
}

/// What a column holds may be read as texts, and these are its texts.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_texts_read(of: Column, v: Value)
    requires
        is_held(of, v),
    ensures
        in_order(as_tested(of.kind, v)),
        textual(v, texts_read(of.kind, v)),
        texts_read(of.kind, v) is List ==> v is List && listed(v).len() > 1,
        texts_read(of.kind, v) is Missing <==> v is Missing,
        !(v is Missing) ==> is_each_text(listed(v), texts_read(of.kind, v)),
{
    hide(text_at);
    hide(meaning::terms::text_of);
    hide(meaning::is_of);
    let u = texts_read(of.kind, v);
    lemma_none_there();
    if v is Missing {
        assert(as_tested(of.kind, v) is Missing);
        assert(u is Missing);
        assert(values_of(v) =~= Seq::empty());
        assert(Seq::<Text>::empty().map_values(a_text()) =~= Seq::empty());
    } else {
        let items = listed(v);
        assert(values_of(v) == items);
        assert forall|i: int| 0 <= i < items.len() implies {
            let x = #[trigger] items[i];
            &&& meaning::terms::text_of(x) is Some
            &&& pieces(true, u).len() == items.len()
            &&& pieces(true, u)[i] == Value::Str(meaning::terms::text_of(x)->0)
        } by {
            let x = items[i];
            assert(meaning::is_of(of.kind, x));
            assert(!(x is List) && !(x is Map) && !(x is Missing));
            if v is List {
                assert(!(v->List_0[i] is Bool));
                assert(!(of.kind is Time));
            }
            lemma_one_text_read(of.kind, x);
            assert(as_text(as_tested(of.kind, x)) is Some) by {
                reveal(meaning::terms::text_of);
                lemma_one_text_read(of.kind, x);
            }
            reveal(text_at);
        }
        lemma_texts_there(items, pieces(true, u));
        if v is List {
            if items.len() == 1 {
                reveal_with_fuel(one, 2);
                assert(!(items[0] is List));
                assert(one(v) == items[0]);
            }
            assert(items.len() > 1);
            assert(!(of.kind is Time));
            assert(as_tested(of.kind, v) == v);
            assert forall|i: int| 0 <= i < items.len() implies super::expression::sides::of_a_list(
                #[trigger] items[i],
            ) by {
                lemma_one_text_read(of.kind, items[i]);
            }
        } else {
            assert(items[0] == v);
            lemma_one_text_read(of.kind, v);
        }
    }
}

/// The texts of some values, where each has one.
proof fn lemma_texts_there(items: Seq<Value>, made: Seq<Value>)
    requires
        made.len() == items.len(),
        forall|i: int|
            0 <= i < items.len() ==> meaning::terms::text_of(#[trigger] items[i]) is Some && made[i]
                == Value::Str(meaning::terms::text_of(items[i])->0),
    ensures
        present(made) == texts_in(items).map_values(a_text()),
{
    hide(meaning::terms::text_of);
    let some = |x: Value| meaning::terms::text_of(x) is Some;
    let there = |x: Value| !(x is Missing);
    lemma_all_kept(items, some);
    assert forall|i: int| 0 <= i < made.len() implies there(#[trigger] made[i]) by {
        assert(items[i] == items[i]);
        assert(made[i] == Value::Str(meaning::terms::text_of(items[i])->0));
    }
    lemma_all_kept(made, there);
    super::cells::lemma_same_filter(items, some, |x: Value| meaning::terms::text_of(x) is Some);
    super::cells::lemma_same_filter(made, there, |v: Value| !(v is Missing));
    assert(present(made) == made);
    assert(texts_in(items).len() == items.len());
    assert(made =~= texts_in(items).map_values(a_text()));
}

/// A filter that every item passes changes nothing.
pub(in crate::spl) proof fn lemma_all_kept<T>(items: Seq<T>, keep: spec_fn(T) -> bool)
    requires
        forall|i: int| 0 <= i < items.len() ==> keep(#[trigger] items[i]),
    ensures
        items.filter(keep) == items,
    decreases items.len(),
{
    reveal(Seq::filter);
    if items.len() > 0 {
        let front = items.drop_last();
        assert forall|i: int| 0 <= i < front.len() implies keep(#[trigger] front[i]) by {
            assert(front[i] == items[i]);
        }
        lemma_all_kept(front, keep);
        assert(front.push(items.last()) =~= items);
    }
}

// ---- What the node says
/// What an aggregate reads of a row.
pub(in crate::spl) open spec fn ask_read(cols: Layout, a: Asked, v: Value) -> Value {
    if is_raw(a.function) {
        v
    } else if a.function is Percentile {
        numbers_of_kind(meaning::stages::statistics::known_read(cols, a.of).kind, v)
    } else if adds(a.function) {
        amounts_of(meaning::stages::statistics::known_read(cols, a.of).kind, v)
    } else if by_time(a.function) {
        first_of(v)
    } else if by_turn(a.function) {
        last_of(v)
    } else if a.function is List {
        as_tested(meaning::stages::statistics::known_read(cols, a.of).kind, v)
    } else {
        texts_read(meaning::stages::statistics::known_read(cols, a.of).kind, v)
    }
}

/// Whether an aggregate of the module is the one that is asked, which reads `t`.
pub(in crate::spl) open spec fn is_ask(
    cols: Layout,
    ask: Asked,
    name: Text,
    t: Source,
    a: means::Aggregate,
) -> bool {
    &&& a.name == name
    &&& a.estimate is None || ask.function is Percentile
    &&& a.condition is None || ask.of is Says
    &&& if ask.of is Rows {
        a.of is None && a.agg is Count && a.order is None
    } else if ask.of is Says {
        &&& a.of is None && a.agg is Count && a.order is None
        &&& a.condition matches Some(c) && t matches Source::If(p) && crate::made::says(
            p.formal(),
            c,
        )
    } else if by_turn(ask.function) {
        &&& a.of matches Some(x) && t matches Source::Of(t) && says_term(t.formal(), x)
        &&& as_turned(ask.function, a)
    } else if ask.function is List {
        &&& a.of matches Some(x) && t matches Source::Of(t) && says_term(t.formal(), x)
        &&& as_listing(a)
    } else {
        &&& a.each || is_timed(cols, ask) || by_time(ask.function)
        &&& a.of matches Some(x) && t matches Source::Of(t) && says_term(t.formal(), x)
        &&& match ask.function {
            Function::Count => a.agg is Count && a.order is None,
            Function::Distinct => a.agg is Distinct && a.order is None,
            Function::Sum => a.agg is Sum && a.order is None && a.empty == Some(Value::Missing),
            Function::Mean => a.agg is Avg && a.order is None && a.empty == Some(Value::Missing),
            Function::Least => a.agg is Min && a.order is None && a.empty == Some(Value::Missing),
            Function::Greatest => a.agg is Max && a.order is None && a.empty == Some(
                Value::Missing,
            ),
            Function::Deviation(_) | Function::Variance(_) => as_spread(ask.function, a)
                && a.order is None,
            Function::Earliest | Function::Latest => as_ended(cols, ask.function, a),
            Function::Percentile(_) => as_share(ask.function, a),
            // The greatest: the least stands in a column beside it until the `map`.
            Function::Range => a.agg is Max && a.order is None && a.empty == Some(Value::Missing),
            _ => a.agg is Distincts && (forall|w: World| #[trigger] by_value(w, a)) && a.max is None
                && a.empty == Some(Value::Missing),
        }
    }
}

/// Whether the terms of the aggregates read what they are asked.
pub(in crate::spl) open spec fn asks_read(
    me: Lowering,
    from: Table,
    asks: Seq<Asked>,
    terms: Seq<Source>,
) -> bool {
    &&& terms.len() == asks.len()
    &&& forall|j: int|
        0 <= j < asks.len() ==> ((#[trigger] asks[j]).of matches Of::Says(e)
            ==> terms[j] matches Source::If(p) && test_said(me, from, e, p))
    &&& forall|j: int|
        0 <= j < asks.len() ==> ((#[trigger] asks[j]).of matches Of::Field(name)
            ==> terms[j] matches Source::Of(t) && if is_raw(asks[j].function) {
            reads_field(me, from, name, t)
        } else if asks[j].function is Percentile {
            reads_numbered(me, from, name, t)
        } else if adds(asks[j].function) {
            reads_numbers(me, from, name, t)
        } else if by_time(asks[j].function) {
            reads_first(me, from, name, t)
        } else if by_turn(asks[j].function) {
            reads_last(me, from, name, t)
        } else if asks[j].function is List {
            reads_plain(me, from, name, t)
        } else if asks[j].function is Range {
            reads_doubles(me, from, name, t)
        } else {
            reads_texts(me, from, name, t)
        })
}

/// The `group` of a plan: what the `map` after it is of, where one of the aggregates needs one.
pub(in crate::spl) open spec fn core(p: means::Plan) -> means::Plan {
    match p {
        means::Plan::Map { input, .. } => *input,
        _ => p,
    }
}

/// Where the `group` of a plan stands.
pub(in crate::spl) open spec fn core_at(p: means::Plan, at: Scope) -> Scope {
    if p is Map {
        at.part(0)
    } else {
        at
    }
}

/// The aggregates of a plan that are asked, each in its own column.
pub(in crate::spl) open spec fn mains(p: means::Plan, asks: Seq<Asked>) -> Seq<means::Aggregate> {
    core(p)->Group_aggs.take(asks.len() as int)
}

/// Whether an aggregate has the least number of what a `range` reads.
pub(in crate::spl) open spec fn is_low(ask: Asked, t: Source, a: means::Aggregate) -> bool {
    &&& a.name == low_name(ask.name)
    &&& a.estimate is None && a.condition is None && a.each
    &&& a.of matches Some(x) && t matches Source::Of(t) && says_term(t.formal(), x)
    &&& a.agg is Min && a.order is None && a.empty == Some(Value::Missing)
}

/// Whether a term takes the least number of a `range` from the greatest.
pub(in crate::spl) open spec fn takes_low(x: means::Term, name: Text) -> bool {
    forall|w: World, here: Scope|
        #![trigger gives(w, x, here, lowered(here.row, name))]
        gives(w, x, here, lowered(here.row, name))
}

/// What the greatest number of a row less the least is.
pub(in crate::spl) open spec fn lowered(row: Record, name: Text) -> Value {
    arithmetic(
        Operation::Subtract,
        one(column_at(Value::Map(row), column_of(name))),
        one(column_at(Value::Map(row), low_name(name))),
    )
}

/// The columns that the `map` takes away.
pub(in crate::spl) open spec fn low_names(asks: Seq<Asked>) -> Seq<Text> {
    ranges(asks).map_values(|j: int| low_name(asks[j].name))
}

/// Whether a plan is the node: the keys that `keys` read, and the aggregates that read `terms`.
/// Where a `range` is asked, it is a `map` of that, which takes the least from the greatest.
pub(in crate::spl) open spec fn is_groups(
    from: Table,
    by: Seq<Text>,
    asks: Seq<Asked>,
    keys: Seq<Term>,
    terms: Seq<Source>,
    p: means::Plan,
) -> bool {
    &&& core(p) matches means::Plan::Group {
        input,
        names,
        keys: held,
        aggs,
        max_groups,
        past,
        on_empty,
    } && {
        &&& says_plan(from.plan.formal(), *input)
        &&& names == columns_of(by)
        &&& held.terms.len() == by.len()
        &&& forall|k: int|
            0 <= k < by.len() ==> says_term(keys[k].formal(), #[trigger] held.terms[k])
        &&& by.len() > 0 ==> held.missing == Some(means::Choice::Set(MissingKey::Drop))
        &&& held.list == means::Choice::Set(ListKey::Every) || forall|k: int|
            0 <= k < by.len() ==> !known_of(cols_of(from), #[trigger] by[k]).list
        &&& max_groups is None
        &&& by.len() == 0 ==> on_empty == Some(means::Choice::Set(OnEmpty::Row))
        &&& aggs.len() == asks.len() + ranges(asks).len()
        &&& forall|j: int|
            0 <= j < asks.len() ==> is_ask(
                cols_of(from),
                asks[j],
                column_of(asks[j].name),
                terms[j],
                #[trigger] aggs[j],
            )
        &&& forall|j: int|
            0 <= j < asks.len() && is_ordered(asks[j]) ==> runs_so(from.order, #[trigger] aggs[j])
        &&& forall|m: int|
            0 <= m < ranges(asks).len() ==> is_low(
                asks[#[trigger] ranges(asks)[m]],
                terms[ranges(asks)[m]],
                aggs[asks.len() + m],
            )
    }
    &&& is_lowered(asks, p)
}

/// Whether a plan is a `map` that takes the least from the greatest where a `range` is asked, and
/// none where none is.
pub(in crate::spl) open spec fn is_lowered(asks: Seq<Asked>, p: means::Plan) -> bool {
    if ranges(asks).len() == 0 {
        !(p is Map)
    } else {
        p matches means::Plan::Map { set, keep, drop, .. } && {
            &&& keep is None && drop.names == low_names(asks) && drop.like.len() == 0
            &&& set.len() == ranges(asks).len()
            &&& forall|m: int|
                0 <= m < set.len() ==> (#[trigger] set[m]).0 == column_of(
                    asks[ranges(asks)[m]].name,
                ) && takes_low(set[m].1, asks[ranges(asks)[m]].name)
        }
    }
}

/// Whether an order is that of the columns of some fields, upwards.
pub(in crate::spl) open spec fn runs_by(order: Running, by: Seq<Text>) -> bool {
    order matches Running::By(keys) && keys@.len() == by.len() && forall|k: int|
        0 <= k < by.len() ==> {
            &&& !(#[trigger] keys@[k]).1
            &&& reads(keys@[k].0, column_of(by[k]))
            &&& keys@[k].0.formal() == field_json(column_of(by[k]))
        }
}

/// The keys of an order.
pub(in crate::spl) open spec fn run_keys(order: Running) -> Seq<(Term, bool)> {
    match order {
        Running::By(keys) => keys@,
        Running::Unknown => Seq::empty(),
    }
}

/// Its keys are known of each row.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_by_known(
    all: crate::told::plans::Names,
    order: Running,
    by: Seq<Text>,
    new: spec_fn(Ground, Record) -> Seq<Value>,
)
    requires
        runs_by(order, by),
        forall|g: Ground, row: Record| #[trigger] new(g, row) == key_values(by)(row),
    ensures
        order_known(all, order, new),
{
    let held = run_keys(order);
    assert forall|w: World, here: Scope, k: int|
        has_plans(w, all) && is_plain_row(here.row) && 0 <= k < held.len() implies #[trigger] worth(
        w,
        held[k].0,
        here,
        new(ground(w), here.row)[k],
    ) by {
        let n = column_of(by[k]);
        lemma_reads_itself(here.row, n);
        assert(reads(held[k].0, n));
        assert(worth(w, held[k].0, here, one(column_at(Value::Map(here.row), n))));
    }
    assert forall|g: Ground, row: Record, k: int|
        is_plain_row(row) && 0 <= k < held.len() implies is_flat(#[trigger] new(g, row)[k]) && one(
        new(g, row)[k],
    ) == new(g, row)[k] by {
        let n = column_of(by[k]);
        lemma_reads_itself(row, n);
        lemma_one_twice(cell(row, n));
    }
    assert forall|g: Ground, a: Record, b: Record, k: int|
        #![trigger new(g, a)[k], new(g, b)[k]]
        is_plain_row(a) && is_plain_row(b) && 0 <= k < held.len() && (forall|name: Text|
            names_field(held[k].0.formal(), name) ==> #[trigger] column_at(Value::Map(a), name)
                == column_at(Value::Map(b), name)) implies new(g, a)[k] == new(g, b)[k] by {
        let n = column_of(by[k]);
        lemma_reads_itself(a, n);
        lemma_reads_itself(b, n);
        assert(held[k].0.formal() == field_json(n));
        lemma_field_json(n);
        assert(column_at(Value::Map(a), n) == column_at(Value::Map(b), n));
    }
    assert(keys_known(all, held, new));
}

// ---- One run
/// What the keys read of a row.
pub(in crate::spl) open spec fn keys_read(s: Searched, cols: Layout, by: Seq<Text>) -> spec_fn(
    Record,
) -> Seq<Value> {
    |row: Record|
        Seq::new(
            by.len(),
            |k: int| texts_read(known_of(cols, by[k]).kind, field_of(s, cols, row, by[k])),
        )
}

/// What a field holds in a row that an expression may be asked of.
pub(in crate::spl) proof fn lemma_field_held(
    g: Ground,
    of: Whole,
    cols: Layout,
    row: Record,
    name: Text,
)
    requires
        is_row(g, of, cols, row),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        is_held(known_of(cols, name), field_of(asks_of(g, of), cols, row, name)),
{
    lemma_known_held(g, of, cols, row, name);
    lemma_reads_itself(row, place_of(cols, name));
}

/// The rows of a table that hold what is known, as the keys read them.
#[verifier::spinoff_prover]
proof fn lemma_keys_read(g: Ground, of: Whole, cols: Layout, by: Seq<Text>, row: Record)
    requires
        is_row(g, of, cols, row),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        ({
            let s = asks_of(g, of);
            let u = keys_read(s, cols, by)(row);
            &&& all_textual(cells_of(s, cols, by)(row), u)
            &&& forall|k: int| 0 <= k < ways(u).len() ==> is_texts(by.len())(#[trigger] ways(u)[k])
            &&& (forall|k: int| 0 <= k < by.len() ==> !known_of(cols, #[trigger] by[k]).list)
                ==> all_single(u)
        }),
{
    hide(is_row);
    hide(texts_read);
    hide(textual);
    hide(is_held);
    hide(field_of);
    hide(known_of);
    let s = asks_of(g, of);
    let u = keys_read(s, cols, by)(row);
    let cells = cells_of(s, cols, by)(row);
    assert forall|k: int| 0 <= k < by.len() implies textual(#[trigger] cells[k], u[k]) && (
    !known_of(cols, by[k]).list ==> !(u[k] is List)) by {
        lemma_field_held(g, of, cols, row, by[k]);
        lemma_texts_read(known_of(cols, by[k]), cells[k]);
        reveal(is_held);
    }
    assert(all_textual(cells, u));
    lemma_ways_texts(cells, u);
    assert(cells.len() == by.len());
    if forall|k: int| 0 <= k < by.len() ==> !known_of(cols, #[trigger] by[k]).list {
        assert forall|k: int| 0 <= k < u.len() implies !(one(#[trigger] u[k]) is List) by {
            assert(textual(cells[k], u[k]));
            assert(!known_of(cols, by[k]).list);
        }
    }
}

/// The keys of the node on a row.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_key_gives(
    me: Lowering,
    from: Table,
    w: World,
    here: Scope,
    by: Seq<Text>,
    k: int,
    t: Term,
    x: means::Term,
)
    requires
        has_plans(w, names(me)),
        is_row(ground(w), me.whole(), cols_of(from), here.row),
        me.elements() == Map::<Text, Text>::empty(),
        0 <= k < by.len(),
        reads_texts(me, from, by[k], t),
        says_term(t.formal(), x),
    ensures
        gives(
            w,
            x,
            here,
            keys_read(asks_of(ground(w), me.whole()), cols_of(from), by)(here.row)[k],
        ),
{
    hide(is_row);
    let (g, of, cols) = (ground(w), me.whole(), cols_of(from));
    let on = on_row(asks_of(g, of), cols, here.row);
    lemma_asked(me, from, w, here);
    assert(me.fits(from, on, w, here));
    let kind = known_of(cols, by[k]);
    lemma_field_held(g, of, cols, here.row, by[k]);
    lemma_texts_read(kind, meaning::field(on, by[k]));
    assert(worth(w, t, here, texts_read(kind.kind, meaning::field(on, by[k]))));
}

/// The aggregates of the node are those that are asked.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_ask_so(
    me: Lowering,
    from: Table,
    w: World,
    at: Scope,
    asks: Seq<Asked>,
    terms: Seq<Source>,
    j: int,
    name: Text,
    a: means::Aggregate,
    good: spec_fn(Record) -> bool,
    value: spec_fn(Record) -> Value,
)
    requires
        has_plans(w, names(me)),
        me.elements() == Map::<Text, Text>::empty(),
        0 <= j < asks.len(),
        is_told(cols_of(from), asks[j]),
        asks_read(me, from, asks, terms),
        is_ask(cols_of(from), asks[j], name, terms[j], a),
        forall|row: Record| #[trigger]
            good(row) ==> is_row(ground(w), me.whole(), cols_of(from), row) && row_reached(
                asks_of(ground(w), me.whole()),
                cols_of(from),
                asks,
                row,
            ),
        forall|row: Record| #[trigger]
            value(row) == ask_read(
                cols_of(from),
                asks[j],
                read_of(asks_of(ground(w), me.whole()), cols_of(from), row, asks[j].of),
            ),
    ensures
        asks_so(w, asks_of(ground(w), me.whole()), cols_of(from), asks[j], a, at, good, value),
{
    hide(is_row);
    hide(as_share);
    let (g, of, cols) = (ground(w), me.whole(), cols_of(from));
    let s = asks_of(g, of);
    let ask = asks[j];
    assert(a.estimate is None && !(ask.function is Percentile));
    if let Of::Says(e) = ask.of {
        let p = terms[j]->If_0;
        let c = a.condition->0;
        assert(super::expression::told_covered(cols, e)) by {
            reveal(is_told_test);
        }
        assert forall|there: Scope|
            #![trigger within(there, at)]
            within(there, at) && good(there.row) implies crate::told::tells(
            w,
            c,
            there,
            holds_of(s, cols, e)(there.row),
        ) by {
            let on = on_row(s, cols, there.row);
            lemma_asked(me, from, w, there);
            assert(is_asked(me, from, on, w, there));
            assert(crate::told::true_when(w, p, there, told_truth(on, e)));
        }
    }
    if let Of::Field(name) = ask.of {
        let t = terms[j]->Of_0;
        let x = a.of->0;
        let known = known_of(cols, name);
        assert forall|row: Record| #[trigger] good(row) implies is_held(
            known,
            read_of(s, cols, row, ask.of),
        ) && textual(
            read_of(s, cols, row, ask.of),
            texts_read(known.kind, read_of(s, cols, row, ask.of)),
        ) && in_order(as_tested(known.kind, read_of(s, cols, row, ask.of))) by {
            lemma_field_held(g, of, cols, row, name);
            lemma_texts_read(known, field_of(s, cols, row, name));
        }
        assert forall|there: Scope|
            #![trigger within(there, at)]
            within(there, at) && good(there.row) implies gives(w, x, there, value(there.row)) by {
            let on = on_row(s, cols, there.row);
            lemma_asked(me, from, w, there);
            assert(me.fits(from, on, w, there));
            assert(value(there.row) == ask_read(cols, ask, meaning::field(on, name)));
            assert(worth(w, t, there, value(there.row)));
        }
        if by_time(ask.function) {
            assert(reads_ends(s, cols, ask, good, value)) by {
                assert forall|row: Record| #[trigger] good(row) implies {
                    let time = field_of(s, cols, row, "_time"@);
                    &&& is_held(known_of(cols, "_time"@), time)
                    &&& spot(cols)(row) == seq![opentide_semantics::value::key(time)]
                    &&& value(row) == first_of(read_of(s, cols, row, ask.of))
                } by {
                    lemma_field_held(g, of, cols, row, "_time"@);
                }
            }
        } else if adds(ask.function) {
            lemma_numbers_read(g, of, cols, ask, name, good, value);
        } else if is_raw(ask.function) {
            assert(reads_items(s, cols, ask, a.each, good, value)) by {
                assert forall|row: Record| #[trigger] good(row) implies {
                    let items = values_of(read_of(s, cols, row, ask.of));
                    &&& present(pieces(a.each, value(row))) == items
                    &&& may_read(cols, ask, items)
                } by {
                    lemma_as_many(known, field_of(s, cols, row, name), a.each);
                    lemma_may_read(cols, ask, name, field_of(s, cols, row, name));
                }
            }
        } else {
            assert forall|row: Record| #[trigger] good(row) implies textual(
                read_of(s, cols, row, ask.of),
                value(row),
            ) by {
                assert(value(row) == texts_read(known.kind, read_of(s, cols, row, ask.of)));
            }
            if ask.function is Values {
                assert(by_value(w, a));
            }
        }
    }
}

/// What a column holds an aggregate may read.
proof fn lemma_may_read(cols: Layout, ask: Asked, name: Text, v: Value)
    requires
        ask.of == Of::Field(name),
        is_told(cols, ask),
        is_held(known_of(cols, name), v),
    ensures
        may_read(cols, ask, values_of(v)),
{
    let of = known_of(cols, name);
    if !(v is Missing) {
        let items = listed(v);
        assert forall|i: int| 0 <= i < items.len() implies may_read_one(
            cols,
            ask,
            #[trigger] items[i],
        ) by {
            let x = items[i];
            assert(meaning::is_of(of.kind, x));
            assert(!(x is List) && !(x is Map) && !(x is Missing));
            if v is List {
                assert(!(v->List_0[i] is Duration));
            }
        }
    }
}

/// The values that are there are those that the field has.
proof fn lemma_as_many(of: Column, v: Value, each: bool)
    requires
        is_held(of, v),
        each || of.kind is Time,
    ensures
        present(pieces(each, v)) == values_of(v),
{
    if !each {
        assert(pieces(false, v) =~= seq![one(v)]);
        assert(pieces(true, v) =~= seq![one(v)]);
    }
    let there = |x: Value| !(x is Missing);
    if v is Missing {
        assert(present(pieces(true, v)) =~= Seq::empty()) by {
            reveal_with_fuel(Seq::filter, 2);
            assert(pieces(true, v) =~= seq![Value::Missing]);
            assert(seq![Value::Missing].drop_last() =~= Seq::empty());
        }
    } else {
        let items = pieces(true, v);
        assert forall|i: int| 0 <= i < items.len() implies there(#[trigger] items[i]) by {
            assert(!(listed(v)[i] is Missing) && !(listed(v)[i] is List));
        }
        lemma_all_kept(items, there);
        super::cells::lemma_same_filter(items, there, |v: Value| !(v is Missing));
        assert(items =~= listed(v)) by {
            assert forall|i: int| 0 <= i < items.len() implies #[trigger] items[i] == listed(
                v,
            )[i] by {
                assert(!(listed(v)[i] is List));
            }
        }
    }
}

/// What `first` and `last` read of a row, and the keys of the order of the table.
#[verifier::spinoff_prover]
proof fn lemma_turn_so(
    me: Lowering,
    from: Table,
    w: World,
    at: Scope,
    asks: Seq<Asked>,
    terms: Seq<Source>,
    j: int,
    name: Text,
    a: means::Aggregate,
    table: Tuples,
    members: Seq<int>,
    turn: opentide_semantics::env::Site,
    here: Scope,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    found: Seq<int>,
    good: spec_fn(Record) -> bool,
)
    requires
        has_plans(w, names(me)),
        me.elements() == Map::<Text, Text>::empty(),
        0 <= j < asks.len(),
        is_turned(asks[j]),
        asks_read(me, from, asks, terms),
        is_ask(cols_of(from), asks[j], name, terms[j], a),
        runs_so(from.order, a),
        order_known(names(me), from.order, values),
        from.order matches Running::By(keys) && in_turn(
            table,
            ways_run(keys@),
            |row: Record| values(ground(w), row),
            opentide_semantics::env::picked(w.env, turn, table.len()),
            found,
        ),
        forall|row: Record| #[trigger]
            good(row) ==> is_row(ground(w), me.whole(), cols_of(from), row),
        within(here, at),
        crate::told::repeated::all_in(table, members, good),
    ensures
        opentide_semantics::aggregate::aggregate(
            w.env,
            opentide_semantics::meaning::agg(w, a),
            table,
            members,
            turn,
            here,
        ) matches Ok(v) && turned_told(asks_of(ground(w), me.whole()), cols_of(from), asks, found)(
            j,
            table,
            members,
            v,
        ),
{
    hide(is_row);
    hide(as_turned);
    let (g, of, cols) = (ground(w), me.whole(), cols_of(from));
    let s = asks_of(g, of);
    let ask = asks[j];
    let name = ask.of->Field_0;
    let t = terms[j]->Of_0;
    let x = a.of->0;
    let known = known_of(cols, name);
    let value = |row: Record| last_of(read_of(s, cols, row, ask.of));
    let keys = super::table::keys_of(from.order);
    let mine = |row: Record| values(g, row);
    assert(reads_last_of(s, cols, ask, good, value)) by {
        assert forall|row: Record| #[trigger] good(row) implies is_held(
            known,
            read_of(s, cols, row, ask.of),
        ) by {
            lemma_field_held(g, of, cols, row, name);
        }
    }
    assert forall|row: Record| #[trigger] good(row) implies is_plain_row(row) by {
        reveal(is_row);
    }
    assert forall|there: Scope|
        #![trigger within(there, here)]
        within(there, here) && good(there.row) implies gives(w, x, there, value(there.row)) by {
        let on = on_row(s, cols, there.row);
        lemma_asked(me, from, w, there);
        assert(me.fits(from, on, w, there));
        lemma_field_held(g, of, cols, there.row, name);
        assert(value(there.row) == last_of(meaning::field(on, name)));
        assert(worth(w, t, there, value(there.row)));
    }
    assert forall|row: Record| (#[trigger] mine(row)).len() == keys.len() by {
        assert(values(g, row).len() == keys.len());
    }
    assert forall|at: Scope, k: int| good(at.row) && 0 <= k < keys.len() implies #[trigger] worth(
        w,
        keys[k].0,
        at,
        mine(at.row)[k],
    ) by {
        assert(worth(w, keys[k].0, at, values(ground(w), at.row)[k]));
    }
    assert forall|row: Record, k: int| good(row) && 0 <= k < keys.len() implies one(
        #[trigger] mine(row)[k],
    ) == mine(row)[k] by {
        assert(one(values(g, row)[k]) == values(g, row)[k]);
    }
    lemma_turned_told(
        w,
        s,
        cols,
        ask,
        a,
        from.order,
        mine,
        table,
        members,
        turn,
        here,
        found,
        good,
        value,
    );
}

/// What `list` reads of a row, and the keys of the order of the table.
#[verifier::spinoff_prover]
proof fn lemma_list_so(
    me: Lowering,
    from: Table,
    w: World,
    at: Scope,
    asks: Seq<Asked>,
    terms: Seq<Source>,
    j: int,
    name: Text,
    a: means::Aggregate,
    table: Tuples,
    members: Seq<int>,
    turn: opentide_semantics::env::Site,
    here: Scope,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    found: Seq<int>,
    good: spec_fn(Record) -> bool,
)
    requires
        has_plans(w, names(me)),
        me.elements() == Map::<Text, Text>::empty(),
        0 <= j < asks.len(),
        is_listed(cols_of(from), asks[j]),
        asks_read(me, from, asks, terms),
        is_ask(cols_of(from), asks[j], name, terms[j], a),
        runs_so(from.order, a),
        order_known(names(me), from.order, values),
        from.order matches Running::By(keys) && lists_so(
            asks_of(ground(w), me.whole()),
            cols_of(from),
            asks,
            table,
            ways_run(keys@),
            |row: Record| values(ground(w), row),
            found,
        ),
        forall|row: Record| #[trigger]
            good(row) ==> is_row(ground(w), me.whole(), cols_of(from), row),
        within(here, at),
        crate::told::repeated::all_in(table, members, good),
    ensures
        opentide_semantics::aggregate::aggregate(
            w.env,
            opentide_semantics::meaning::agg(w, a),
            table,
            members,
            turn,
            here,
        ) matches Ok(v) && turned_told(asks_of(ground(w), me.whole()), cols_of(from), asks, found)(
            j,
            table,
            members,
            v,
        ),
{
    hide(is_row);
    hide(as_listing);
    let (g, of, cols) = (ground(w), me.whole(), cols_of(from));
    let s = asks_of(g, of);
    let ask = asks[j];
    let name = ask.of->Field_0;
    let t = terms[j]->Of_0;
    let x = a.of->0;
    let known = known_of(cols, name);
    let value = |row: Record| as_tested(known.kind, read_of(s, cols, row, ask.of));
    let keys = super::table::keys_of(from.order);
    let mine = |row: Record| values(g, row);
    assert forall|row: Record| #[trigger] good(row) implies is_held(
        known,
        read_of(s, cols, row, ask.of),
    ) && is_plain_row(row) by {
        lemma_field_held(g, of, cols, row, name);
        reveal(is_row);
    }
    assert forall|there: Scope|
        #![trigger within(there, here)]
        within(there, here) && good(there.row) implies gives(w, x, there, value(there.row)) by {
        let on = on_row(s, cols, there.row);
        lemma_asked(me, from, w, there);
        assert(me.fits(from, on, w, there));
        assert(value(there.row) == as_tested(known.kind, meaning::field(on, name)));
        assert(worth(w, t, there, value(there.row)));
    }
    assert forall|row: Record| (#[trigger] mine(row)).len() == keys.len() by {
        assert(values(g, row).len() == keys.len());
    }
    assert forall|at: Scope, k: int| good(at.row) && 0 <= k < keys.len() implies #[trigger] worth(
        w,
        keys[k].0,
        at,
        mine(at.row)[k],
    ) by {
        assert(worth(w, keys[k].0, at, values(ground(w), at.row)[k]));
    }
    assert forall|row: Record, k: int| good(row) && 0 <= k < keys.len() implies one(
        #[trigger] mine(row)[k],
    ) == mine(row)[k] by {
        assert(one(values(g, row)[k]) == values(g, row)[k]);
    }
    lemma_list_told(w, s, cols, ask, a, from.order, mine, table, members, turn, here, found, good);
}

/// The term of a percentile gives the numbers of its field.
#[verifier::spinoff_prover]
proof fn lemma_share_gives(
    me: Lowering,
    from: Table,
    w: World,
    there: Scope,
    name: Text,
    t: Term,
    x: means::Term,
)
    requires
        has_plans(w, names(me)),
        me.elements() == Map::<Text, Text>::empty(),
        reads_numbered(me, from, name, t),
        says_term(t.formal(), x),
        is_row(ground(w), me.whole(), cols_of(from), there.row),
    ensures
        gives(
            w,
            x,
            there,
            numbers_of_kind(
                known_of(cols_of(from), name).kind,
                field_of(asks_of(ground(w), me.whole()), cols_of(from), there.row, name),
            ),
        ),
{
    hide(is_row);
    hide(numbers_of_kind);
    hide(is_held);
    let (g, of, cols) = (ground(w), me.whole(), cols_of(from));
    let on = on_row(asks_of(g, of), cols, there.row);
    lemma_asked(me, from, w, there);
    assert(me.fits(from, on, w, there));
    lemma_field_held(g, of, cols, there.row, name);
    assert(worth(
        w,
        t,
        there,
        numbers_of_kind(known_of(cols, name).kind, meaning::field(on, name)),
    ));
}

/// The numbers that an aggregate reads of a row are Splunk's.
#[verifier::spinoff_prover]
proof fn lemma_numbers_read(
    g: Ground,
    of: Whole,
    cols: Layout,
    ask: Asked,
    name: Text,
    good: spec_fn(Record) -> bool,
    value: spec_fn(Record) -> Value,
)
    requires
        ask.of == Of::Field(name),
        !(known_of(cols, name).kind is Time),
        cols.elements == Map::<Text, Text>::empty(),
        forall|row: Record| #[trigger] good(row) ==> is_row(g, of, cols, row),
        forall|row: Record| #[trigger]
            value(row) == amounts_of(
                known_of(cols, name).kind,
                field_of(asks_of(g, of), cols, row, name),
            ),
    ensures
        reads_amounts(asks_of(g, of), cols, ask, true, good, value),
{
    hide(is_row);
    hide(amounts_of);
    hide(numbers_in);
    hide(are_bare);
    hide(are_unclocked);
    hide(is_held);
    hide(pieces);
    let s = asks_of(g, of);
    assert forall|row: Record| #[trigger] good(row) implies {
        let read = opentide_semantics::function::present(pieces(true, value(row)));
        &&& are_bare(read)
        &&& are_unclocked(read)
        &&& numbers_in(read, false) == numbers_in(values_of(read_of(s, cols, row, ask.of)), false)
        &&& read.len() == values_of(read_of(s, cols, row, ask.of)).len()
    } by {
        lemma_field_held(g, of, cols, row, name);
        assert(read_of(s, cols, row, ask.of) == field_of(s, cols, row, name));
        lemma_amounts(known_of(cols, name), field_of(s, cols, row, name));
    }
}

/// The numbers that a percentile reads of a row are those that Splunk's reads.
#[verifier::spinoff_prover]
proof fn lemma_shares_row(
    g: Ground,
    of: Whole,
    cols: Layout,
    ask: Asked,
    name: Text,
    good: spec_fn(Record) -> bool,
    value: spec_fn(Record) -> Value,
)
    requires
        ask.of == Of::Field(name),
        !(known_of(cols, name).kind is Time),
        cols.elements == Map::<Text, Text>::empty(),
        forall|row: Record| #[trigger] good(row) ==> is_row(g, of, cols, row),
        forall|row: Record| #[trigger]
            value(row) == numbers_of_kind(
                known_of(cols, name).kind,
                field_of(asks_of(g, of), cols, row, name),
            ),
    ensures
        reads_shares(asks_of(g, of), cols, ask, true, good, value),
{
    hide(is_row);
    hide(numbers_of_kind);
    hide(numbers_in);
    hide(are_bare);
    hide(are_unclocked);
    hide(is_held);
    hide(pieces);
    hide(small_numbers);
    let s = asks_of(g, of);
    assert forall|row: Record| #[trigger] good(row) implies {
        let read = opentide_semantics::function::present(pieces(true, value(row)));
        let items = values_of(read_of(s, cols, row, ask.of));
        &&& are_bare(read)
        &&& are_unclocked(read)
        &&& read.len() <= items.len()
        &&& small_numbers(items) ==> numbers_in(read, false) == numbers_in(
            items.filter(unblanked()),
            false,
        )
    } by {
        lemma_field_held(g, of, cols, row, name);
        assert(read_of(s, cols, row, ask.of) == field_of(s, cols, row, name));
        lemma_numbers(known_of(cols, name), field_of(s, cols, row, name));
    }
}

/// Two lists of bare values that are no times are one.
proof fn lemma_bare_add(a: Seq<Value>, b: Seq<Value>)
    requires
        are_bare(a),
        are_bare(b),
        are_unclocked(a),
        are_unclocked(b),
    ensures
        are_bare(a + b),
        are_unclocked(a + b),
{
    hide(super::counted_sums::is_bare);
    hide(opentide_semantics::number::clocked);
    assert forall|i: int| 0 <= i < (a + b).len() implies super::counted_sums::is_bare(
        #[trigger] (a + b)[i],
    ) && !opentide_semantics::number::clocked(one((a + b)[i])) by {
        if i < a.len() {
            assert((a + b)[i] == a[i]);
        } else {
            assert((a + b)[i] == b[i - a.len()]);
        }
    }
}

/// The parts of a list of small numbers are small.
proof fn lemma_small_parts(a: Seq<Value>, b: Seq<Value>)
    requires
        small_numbers(a + b),
    ensures
        small_numbers(a),
        small_numbers(b),
{
    hide(meaning::stages::statistics::amount);
    assert forall|i: int| 0 <= i < a.len() implies (#[trigger] meaning::stages::statistics::amount(
        a[i],
    ) matches Some(Value::Int(n)) ==> -0x20_0000_0000_0000 < n < 0x20_0000_0000_0000) by {
        assert((a + b)[i] == a[i]);
    }
    assert forall|i: int| 0 <= i < b.len() implies (#[trigger] meaning::stages::statistics::amount(
        b[i],
    ) matches Some(Value::Int(n)) ==> -0x20_0000_0000_0000 < n < 0x20_0000_0000_0000) by {
        assert((a + b)[a.len() + i] == b[i]);
    }
}

/// What a percentile reads of some rows: no more than they hold, and the same numbers.
spec fn shares_as(read: Seq<Value>, held: Seq<Value>) -> bool {
    &&& are_bare(read)
    &&& are_unclocked(read)
    &&& read.len() <= held.len()
    &&& small_numbers(held) ==> numbers_in(read, false) == numbers_in(
        held.filter(unblanked()),
        false,
    )
}

/// What is read of some rows and of one more is read of them all.
#[verifier::spinoff_prover]
proof fn lemma_shares_add(a: Seq<Value>, before: Seq<Value>, b: Seq<Value>, mine: Seq<Value>)
    requires
        shares_as(a, before),
        shares_as(b, mine),
    ensures
        shares_as(a + b, before + mine),
{
    hide(are_bare);
    hide(are_unclocked);
    hide(numbers_in);
    hide(unblanked);
    hide(small_numbers);
    lemma_bare_add(a, b);
    if small_numbers(before + mine) {
        lemma_small_parts(before, mine);
        Seq::filter_distributes_over_add(before, mine, unblanked());
        lemma_numbers_add(a, b);
        lemma_numbers_add(before.filter(unblanked()), mine.filter(unblanked()));
    }
}

/// Of no row nothing is read.
#[verifier::spinoff_prover]
proof fn lemma_no_shares(
    s: Searched,
    cols: Layout,
    ask: Asked,
    each: bool,
    table: Tuples,
    members: Seq<int>,
    value: spec_fn(Record) -> Value,
)
    requires
        members.len() == 0,
    ensures
        shares_as(
            opentide_semantics::function::present(read_by(table, members, each, value)),
            held_in(s, cols, rows_at(table, members), ask.of),
        ),
{
    hide(numbers_in);
    hide(unblanked);
    assert(read_by(table, members, each, value) =~= Seq::empty()) by {
        reveal(read_by);
    }
    reveal(Seq::filter);
    assert(rows_at(table, members) =~= Seq::empty());
    let held = held_in(s, cols, rows_at(table, members), ask.of);
    assert(held =~= Seq::empty());
    assert(held.filter(unblanked()) =~= Seq::empty());
    assert(opentide_semantics::function::present(read_by(table, members, each, value))
        =~= Seq::empty());
}

/// The numbers of the rows of a percentile, one row after another.
#[verifier::spinoff_prover]
proof fn lemma_read_shares(
    s: Searched,
    cols: Layout,
    ask: Asked,
    each: bool,
    table: Tuples,
    members: Seq<int>,
    good: spec_fn(Record) -> bool,
    value: spec_fn(Record) -> Value,
)
    requires
        all_in(table, members, good),
        reads_shares(s, cols, ask, each, good, value),
    ensures
        ({
            let read = opentide_semantics::function::present(read_by(table, members, each, value));
            let held = held_in(s, cols, rows_at(table, members), ask.of);
            &&& are_bare(read)
            &&& are_unclocked(read)
            &&& read.len() <= held.len()
            &&& small_numbers(held) ==> numbers_in(read, false) == numbers_in(
                held.filter(unblanked()),
                false,
            )
        }),
    decreases members.len(),
{
    hide(numbers_in);
    hide(unblanked);
    hide(small_numbers);
    hide(are_bare);
    hide(are_unclocked);
    if members.len() == 0 {
        lemma_no_shares(s, cols, ask, each, table, members, value);
    } else {
        let front = members.drop_last();
        assert(all_in(table, front, good)) by {
            assert forall|k: int| 0 <= k < front.len() implies 0 <= #[trigger] front[k]
                < table.len() by {
                assert(front[k] == members[k]);
            }
        }
        lemma_read_shares(s, cols, ask, each, table, front, good, value);
        let rows = rows_at(table, members);
        assert(rows.drop_last() =~= rows_at(table, front));
        let row = table[members.last()].row;
        assert(rows.last() == row);
        assert(0 <= members[members.len() - 1] < table.len());
        assert(good(row));
        lemma_present_add(read_by(table, front, each, value), pieces(each, value(row)));
        let (a, b) = (
            opentide_semantics::function::present(read_by(table, front, each, value)),
            opentide_semantics::function::present(pieces(each, value(row))),
        );
        let before = held_in(s, cols, rows_at(table, front), ask.of);
        let mine = values_of(read_of(s, cols, row, ask.of));
        assert(held_in(s, cols, rows, ask.of) =~= before + mine);
        assert(read_by(table, members, each, value) =~= read_by(table, front, each, value) + pieces(
            each,
            value(row),
        ));
        assert(shares_as(b, mine));
        lemma_shares_add(a, before, b, mine);
    }
}

/// What is said of a percentile, from its value.
#[verifier::spinoff_prover]
proof fn lemma_share_told(
    s: Searched,
    cols: Layout,
    asks: Seq<Asked>,
    j: int,
    table: Tuples,
    members: Seq<int>,
    found: Seq<int>,
    v: Value,
)
    requires
        is_shared(cols, asks[j]),
        v is Missing || v is Int || v is Real,
        ({
            let held = held_in(s, cols, rows_at(table, members), asks[j].of);
            few_enough(held) ==> share_given(asks[j].function, held, v)
        }),
    ensures
        turned_told(s, cols, asks, found)(j, table, members, v),
{
    hide(held_in);
    hide(numbers_in);
    let ask = asks[j];
    let held = held_in(s, cols, rows_at(table, members), ask.of);
    assert(opentide_semantics::value::one(v) == v);
    if few_enough(held) {
        let kept = held.filter(unblanked());
        assert(numbers_in(kept, false).len() <= held.len()) by {
            reveal(numbers_in);
            lemma_fewer(held, unblanked());
            lemma_fewer(kept, |x: Value| meaning::stages::statistics::amount(x) is Some);
        }
    }
}

/// A filter leaves no more than there were.
proof fn lemma_fewer(items: Seq<Value>, has: spec_fn(Value) -> bool)
    ensures
        items.filter(has).len() <= items.len(),
    decreases items.len(),
{
    reveal(Seq::filter);
    if items.len() > 0 {
        lemma_fewer(items.drop_last(), has);
    }
}

/// What a percentile reads of a row, and what it gives.
#[verifier::spinoff_prover]
proof fn lemma_share_so(
    me: Lowering,
    from: Table,
    w: World,
    at: Scope,
    asks: Seq<Asked>,
    terms: Seq<Source>,
    j: int,
    name: Text,
    a: means::Aggregate,
    table: Tuples,
    members: Seq<int>,
    turn: opentide_semantics::env::Site,
    here: Scope,
    good: spec_fn(Record) -> bool,
    found: Seq<int>,
)
    requires
        has_plans(w, names(me)),
        me.elements() == Map::<Text, Text>::empty(),
        0 <= j < asks.len(),
        is_shared(cols_of(from), asks[j]),
        asks_read(me, from, asks, terms),
        is_ask(cols_of(from), asks[j], name, terms[j], a),
        forall|row: Record| #[trigger]
            good(row) ==> is_row(ground(w), me.whole(), cols_of(from), row),
        within(here, at),
        crate::told::repeated::all_in(table, members, good),
    ensures
        opentide_semantics::aggregate::aggregate(
            w.env,
            opentide_semantics::meaning::agg(w, a),
            table,
            members,
            turn,
            here,
        ) matches Ok(v) && turned_told(asks_of(ground(w), me.whole()), cols_of(from), asks, found)(
            j,
            table,
            members,
            v,
        ),
{
    hide(is_row);
    hide(as_share);
    hide(numbers_in);
    hide(numbers_of_kind);
    hide(reads_numbered);
    hide(small_numbers);
    hide(super::counted_sums::is_bare);
    hide(opentide_semantics::number::clocked);
    hide(share_given);
    hide(turned_told);
    hide(held_in);
    hide(reads_shares);
    hide(opentide_semantics::aggregate::aggregate);
    let (g, of, cols) = (ground(w), me.whole(), cols_of(from));
    let s = asks_of(g, of);
    let ask = asks[j];
    let name = ask.of->Field_0;
    let t = terms[j]->Of_0;
    let x = a.of->0;
    let known = known_of(cols, name);
    let value = |row: Record| numbers_of_kind(known.kind, read_of(s, cols, row, ask.of));
    assert(reads_numbered(me, from, name, t));
    lemma_shares_row(g, of, cols, ask, name, good, value);
    assert forall|there: Scope|
        #![trigger within(there, here)]
        within(there, here) && good(there.row) implies gives(w, x, there, value(there.row)) by {
        lemma_share_gives(me, from, w, there, name, t, x);
    }
    lemma_read_shares(s, cols, ask, a.each, table, members, good, value);
    let rows = rows_at(table, members);
    let held = held_in(s, cols, rows, ask.of);
    lemma_estimates(me, w);
    lemma_share(w, a, ask.function, table, members, turn, here, value, good, held);
    let v = opentide_semantics::aggregate::aggregate(
        w.env,
        opentide_semantics::meaning::agg(w, a),
        table,
        members,
        turn,
        here,
    )->Ok_0;
    lemma_share_told(s, cols, asks, j, table, members, found, v);
}

/// Whether what is said of the aggregates of the `group` is so: of a `range` its greatest number, and
/// of the aggregates after those that are asked the least.
pub(in crate::spl) open spec fn kept_told(
    s: Searched,
    cols: Layout,
    asks: Seq<Asked>,
    found: Seq<int>,
) -> crate::told::repeated::Told {
    |k: int, table: Tuples, members: Seq<int>, v: Value|
        {
            let m = k - asks.len();
            let low = 0 <= m < ranges(asks).len();
            if low || 0 <= k < asks.len() && asks[k].function is Range {
                let j = if low {
                    ranges(asks)[m]
                } else {
                    k
                };
                end_given(
                    numbers_in(held_in(s, cols, rows_at(table, members), asks[j].of), false),
                    !low,
                    v,
                )
            } else {
                turned_told(s, cols, asks, found)(k, table, members, v)
            }
        }
}

/// What a `range` reads of a row, and its greatest and least numbers.
#[verifier::spinoff_prover]
proof fn lemma_range_so(
    me: Lowering,
    from: Table,
    w: World,
    at: Scope,
    asks: Seq<Asked>,
    terms: Seq<Source>,
    j: int,
    greatest: bool,
    a: means::Aggregate,
    table: Tuples,
    members: Seq<int>,
    turn: opentide_semantics::env::Site,
    here: Scope,
    good: spec_fn(Record) -> bool,
)
    requires
        has_plans(w, names(me)),
        me.elements() == Map::<Text, Text>::empty(),
        0 <= j < asks.len(),
        asks[j].function is Range,
        is_said(cols_of(from), asks[j]),
        asks_read(me, from, asks, terms),
        if greatest {
            is_ask(cols_of(from), asks[j], column_of(asks[j].name), terms[j], a)
        } else {
            is_low(asks[j], terms[j], a)
        },
        forall|row: Record| #[trigger]
            good(row) ==> is_row(ground(w), me.whole(), cols_of(from), row),
        within(here, at),
        crate::told::repeated::all_in(table, members, good),
    ensures
        opentide_semantics::aggregate::aggregate(
            w.env,
            opentide_semantics::meaning::agg(w, a),
            table,
            members,
            turn,
            here,
        ) matches Ok(v) && end_given(
            numbers_in(
                held_in(
                    asks_of(ground(w), me.whole()),
                    cols_of(from),
                    rows_at(table, members),
                    asks[j].of,
                ),
                false,
            ),
            greatest,
            v,
        ),
{
    hide(is_row);
    hide(numbers_in);
    hide(held_in);
    hide(is_held);
    hide(doubles);
    hide(end_given);
    hide(opentide_semantics::aggregate::aggregate);
    hide(crate::told::repeated::is_of);
    let (g, of, cols) = (ground(w), me.whole(), cols_of(from));
    let s = asks_of(g, of);
    let ask = asks[j];
    assert(is_ranged(cols, ask));
    let name = ask.of->Field_0;
    let t = terms[j]->Of_0;
    let x = a.of->0;
    let known = known_of(cols, name);
    let value = |row: Record| doubles(known.kind, read_of(s, cols, row, ask.of));
    assert(reads_doubles(me, from, name, t));
    assert forall|row: Record| #[trigger] good(row) implies is_held(
        known,
        read_of(s, cols, row, ask.of),
    ) && value(row) == doubles(known.kind, read_of(s, cols, row, ask.of)) by {
        lemma_field_held(g, of, cols, row, name);
    }
    assert forall|there: Scope|
        #![trigger within(there, here)]
        within(there, here) && good(there.row) implies gives(w, x, there, value(there.row)) by {
        let on = on_row(s, cols, there.row);
        lemma_asked(me, from, w, there);
        assert(me.fits(from, on, w, there));
        lemma_field_held(g, of, cols, there.row, name);
        assert(worth(w, t, there, doubles(known.kind, meaning::field(on, name))));
    }
    crate::told::repeated::lemma_aggregate_of(
        w,
        a,
        table,
        members,
        turn,
        here,
        Some(value),
        None,
        good,
    );
    lemma_read_doubles(s, cols, ask.of, known, table, members, good, value);
    let v = opentide_semantics::aggregate::aggregate(
        w.env,
        opentide_semantics::meaning::agg(w, a),
        table,
        members,
        turn,
        here,
    )->Ok_0;
    let held = numbers_in(held_in(s, cols, rows_at(table, members), ask.of), false);
    super::counted_sums::lemma_numbers_in(held_in(s, cols, rows_at(table, members), ask.of));
    lemma_end(
        w.env,
        a,
        crate::told::repeated::read_of(table, members, a.each, value),
        held,
        greatest,
        v,
    );
}

/// What one aggregate of the `group` says that is in its column as it is.
#[verifier::spinoff_prover]
proof fn lemma_one_told(
    me: Lowering,
    from: Table,
    by: Seq<Text>,
    asks: Seq<Asked>,
    terms: Seq<Source>,
    w: World,
    at: Scope,
    k: int,
    a: means::Aggregate,
    rows: Tuples,
    members: Seq<int>,
    turn: opentide_semantics::env::Site,
    here: Scope,
    order: spec_fn(Ground, Record) -> Seq<Value>,
    found: Seq<int>,
    good: spec_fn(Record) -> bool,
)
    requires
        turns_known(from.order, asks),
        order_known(names(me), from.order, order),
        from.order matches Running::By(keys) ==> in_turn(
            rows,
            ways_run(keys@),
            |row: Record| order(ground(w), row),
            opentide_semantics::env::picked(w.env, turn, rows.len()),
            found,
        ) && lists_so(
            asks_of(ground(w), me.whole()),
            cols_of(from),
            asks,
            rows,
            ways_run(keys@),
            |row: Record| order(ground(w), row),
            found,
        ),
        has_plans(w, names(me)),
        me.elements() == Map::<Text, Text>::empty(),
        keyed_groups(cols_of(from), by, asks),
        asks_read(me, from, asks, terms),
        0 <= k < asks.len(),
        !(asks[k].function is Range),
        is_ask(cols_of(from), asks[k], column_of(asks[k].name), terms[k], a),
        is_ordered(asks[k]) ==> runs_so(from.order, a),
        within(here, at),
        crate::told::repeated::all_in(rows, members, good),
        forall|row: Record| #[trigger]
            good(row) ==> is_row(ground(w), me.whole(), cols_of(from), row) && row_reached(
                asks_of(ground(w), me.whole()),
                cols_of(from),
                asks,
                row,
            ),
    ensures
        opentide_semantics::aggregate::aggregate(
            w.env,
            opentide_semantics::meaning::agg(w, a),
            rows,
            members,
            turn,
            here,
        ) matches Ok(v) && turned_told(asks_of(ground(w), me.whole()), cols_of(from), asks, found)(
            k,
            rows,
            members,
            v,
        ),
{
    hide(is_row);
    hide(asks_so);
    hide(asks_read);
    hide(is_ask);
    hide(is_told);
    hide(row_reached);
    let (g, of, cols) = (ground(w), me.whole(), cols_of(from));
    let s = asks_of(g, of);
    assert(asks[k] == asks[k]);
    assert(is_said(cols, asks[k]));
    let value = |row: Record| ask_read(cols, asks[k], read_of(s, cols, row, asks[k].of));
    assert(is_ask(cols, asks[k], column_of(asks[k].name), terms[k], a));
    if by_turn(asks[k].function) {
        assert(is_turned(asks[k])) by {
            reveal(is_told);
        }
        lemma_turn_so(
            me,
            from,
            w,
            at,
            asks,
            terms,
            k,
            column_of(asks[k].name),
            a,
            rows,
            members,
            turn,
            here,
            order,
            found,
            good,
        );
    } else if asks[k].function is List {
        assert(is_listed(cols, asks[k])) by {
            reveal(is_told);
        }
        lemma_list_so(
            me,
            from,
            w,
            at,
            asks,
            terms,
            k,
            column_of(asks[k].name),
            a,
            rows,
            members,
            turn,
            here,
            order,
            found,
            good,
        );
    } else if asks[k].function is Percentile {
        assert(is_shared(cols, asks[k])) by {
            reveal(is_told);
        }
        lemma_share_so(
            me,
            from,
            w,
            at,
            asks,
            terms,
            k,
            column_of(asks[k].name),
            a,
            rows,
            members,
            turn,
            here,
            good,
            found,
        );
    } else {
        assert(is_told(cols, asks[k]));
        lemma_ask_so(me, from, w, at, asks, terms, k, column_of(asks[k].name), a, good, value);
        lemma_ask_told(w, s, cols, asks, k, a, at, good, value, rows, members, turn, here);
    }
}

/// What the `group` gives in one run. `found` has the rows in the order of the table, and those that
/// tie as the node picks them, where an aggregate goes by it.
#[verifier::spinoff_prover]
proof fn lemma_keyed_core(
    me: Lowering,
    from: Table,
    by: Seq<Text>,
    asks: Seq<Asked>,
    keys: Seq<Term>,
    terms: Seq<Source>,
    w: World,
    whole: means::Plan,
    p: means::Plan,
    at: Scope,
    rows: Tuples,
    order: spec_fn(Ground, Record) -> Seq<Value>,
    found: Seq<int>,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
    fine: spec_fn(Seq<Value>) -> bool,
)
    requires
        turns_known(from.order, asks),
        order_known(names(me), from.order, order),
        from.order matches Running::By(keys) ==> in_turn(
            rows,
            ways_run(keys@),
            |row: Record| order(ground(w), row),
            opentide_semantics::env::picked(w.env, group_turn(at), rows.len()),
            found,
        ) && lists_so(
            asks_of(ground(w), me.whole()),
            cols_of(from),
            asks,
            rows,
            ways_run(keys@),
            |row: Record| order(ground(w), row),
            found,
        ),
        has_plans(w, names(me)),
        me.elements() == Map::<Text, Text>::empty(),
        keyed_groups(cols_of(from), by, asks),
        keys.len() == by.len(),
        forall|row: Record| (#[trigger] values(row)).len() == by.len(),
        forall|here: Scope, k: int, x: means::Term|
            within(here, at) && good(here.row) && 0 <= k < by.len() && #[trigger] says_term(
                keys[k].formal(),
                x,
            ) ==> #[trigger] gives(w, x, here, values(here.row)[k]),
        (forall|k: int| 0 <= k < by.len() ==> !known_of(cols_of(from), #[trigger] by[k]).list)
            ==> forall|row: Record| #[trigger] good(row) ==> all_single(values(row)),
        forall|row: Record, k: int|
            #![trigger ways(values(row))[k]]
            good(row) && 0 <= k < ways(values(row)).len() ==> fine(ways(values(row))[k]),
        forall|k: Seq<Value>| #[trigger] fine(k) ==> k.len() == by.len(),
        asks_read(me, from, asks, terms),
        is_groups(from, by, asks, keys, terms, whole),
        p == core(whole),
        gives_table(w, *p->Group_input, at.part(0)) == Ok::<Tuples, opentide_semantics::env::Stop>(
            rows,
        ),
        forall|i: int| 0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
        forall|row: Record| #[trigger]
            good(row) ==> is_row(ground(w), me.whole(), cols_of(from), row) && row_reached(
                asks_of(ground(w), me.whole()),
                cols_of(from),
                asks,
                row,
            ),
    ensures
        ({
            let s = asks_of(ground(w), me.whole());
            gives_table(w, p, at) matches Ok(out) && is_group_table(
                rows,
                p->Group_names,
                p->Group_aggs,
                values,
                kept_told(s, cols_of(from), asks, found),
                by.len() == 0,
                fine,
                out,
            )
        }),
{
    hide(is_row);
    hide(asks_read);
    hide(is_ask);
    hide(is_told);
    hide(turned_told);
    hide(end_given);
    hide(is_low);
    hide(is_lowered);
    hide(row_reached);
    let (g, of, cols) = (ground(w), me.whole(), cols_of(from));
    let s = asks_of(g, of);
    let told = kept_told(s, cols, asks, found);
    lemma_ranges(asks);
    let turn = group_turn(at);
    if let means::Plan::Group { input, names, keys: held, aggs, max_groups, past, on_empty } = p {
        assert forall|row: Record| #[trigger] good(row) implies taken(w.env, held.list) is Every
            || all_single(values(row)) by {}
        assert forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k
                < held.terms.len() implies #[trigger] gives(
            w,
            held.terms[k],
            here,
            values(here.row)[k],
        ) by {
            assert(says_term(keys[k].formal(), held.terms[k]));
        }
        assert(each_told_at(w, aggs, at, good, rows, turn, told)) by {
            reveal(each_told_at);
            assert forall|k: int, members: Seq<int>, here: Scope|
                0 <= k < aggs.len() && within(here, at) && crate::told::repeated::all_in(
                    rows,
                    members,
                    good,
                ) implies (#[trigger] opentide_semantics::aggregate::aggregate(
                w.env,
                opentide_semantics::meaning::agg(w, aggs[k]),
                rows,
                members,
                turn,
                here,
            ) matches Ok(v) && told(k, rows, members, v)) by {
                if k < asks.len() && !(asks[k].function is Range) {
                    lemma_one_told(
                        me,
                        from,
                        by,
                        asks,
                        terms,
                        w,
                        at,
                        k,
                        aggs[k],
                        rows,
                        members,
                        turn,
                        here,
                        order,
                        found,
                        good,
                    );
                } else {
                    let j = if k < asks.len() {
                        k
                    } else {
                        ranges(asks)[k - asks.len()]
                    };
                    assert(k >= asks.len() ==> is_low(asks[j], terms[j], aggs[k]));
                    assert(k < asks.len() ==> is_ask(
                        cols,
                        asks[j],
                        column_of(asks[j].name),
                        terms[j],
                        aggs[k],
                    ));
                    lemma_range_so(
                        me,
                        from,
                        w,
                        at,
                        asks,
                        terms,
                        j,
                        k < asks.len(),
                        aggs[k],
                        rows,
                        members,
                        turn,
                        here,
                        good,
                    );
                }
            }
        }
        lemma_repeated_group(w, p, at, values, told, good, fine, rows);
    }
}

/// What the node gives in one run. `found` has the rows in the order of the table, and those that
/// tie as the node picks them, where an aggregate goes by it.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_keyed_node(
    me: Lowering,
    from: Table,
    by: Seq<Text>,
    asks: Seq<Asked>,
    keys: Seq<Term>,
    terms: Seq<Source>,
    w: World,
    p: means::Plan,
    at: Scope,
    rows: Tuples,
    order: spec_fn(Ground, Record) -> Seq<Value>,
    found: Seq<int>,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
    fine: spec_fn(Seq<Value>) -> bool,
)
    requires
        turns_known(from.order, asks),
        order_known(names(me), from.order, order),
        from.order matches Running::By(keys) ==> in_turn(
            rows,
            ways_run(keys@),
            |row: Record| order(ground(w), row),
            opentide_semantics::env::picked(w.env, group_turn(core_at(p, at)), rows.len()),
            found,
        ) && lists_so(
            asks_of(ground(w), me.whole()),
            cols_of(from),
            asks,
            rows,
            ways_run(keys@),
            |row: Record| order(ground(w), row),
            found,
        ),
        has_plans(w, names(me)),
        me.elements() == Map::<Text, Text>::empty(),
        keyed_groups(cols_of(from), by, asks),
        keys.len() == by.len(),
        forall|row: Record| (#[trigger] values(row)).len() == by.len(),
        forall|here: Scope, k: int, x: means::Term|
            within(here, at) && good(here.row) && 0 <= k < by.len() && #[trigger] says_term(
                keys[k].formal(),
                x,
            ) ==> #[trigger] gives(w, x, here, values(here.row)[k]),
        (forall|k: int| 0 <= k < by.len() ==> !known_of(cols_of(from), #[trigger] by[k]).list)
            ==> forall|row: Record| #[trigger] good(row) ==> all_single(values(row)),
        forall|row: Record, k: int|
            #![trigger ways(values(row))[k]]
            good(row) && 0 <= k < ways(values(row)).len() ==> fine(ways(values(row))[k]),
        forall|k: Seq<Value>| #[trigger]
            fine(k) ==> k.len() == by.len() && forall|i: int|
                0 <= i < k.len() ==> is_flat(one(#[trigger] k[i])),
        asks_read(me, from, asks, terms),
        is_groups(from, by, asks, keys, terms, p),
        gives_table(w, *core(p)->Group_input, core_at(p, at).part(0)) == Ok::<
            Tuples,
            opentide_semantics::env::Stop,
        >(rows),
        forall|i: int| 0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
        forall|row: Record| #[trigger]
            good(row) ==> is_row(ground(w), me.whole(), cols_of(from), row) && row_reached(
                asks_of(ground(w), me.whole()),
                cols_of(from),
                asks,
                row,
            ),
    ensures
        ({
            let s = asks_of(ground(w), me.whole());
            gives_table(w, p, at) matches Ok(out) && is_group_table(
                rows,
                core(p)->Group_names,
                mains(p, asks),
                values,
                turned_told(s, cols_of(from), asks, found),
                by.len() == 0,
                fine,
                out,
            )
        }),
{
    hide(is_row);
    hide(row_reached);
    hide(asks_read);
    hide(is_ask);
    hide(is_low);
    hide(keyed_groups);
    hide(turned_told);
    hide(is_group_table);
    hide(takes_low);
    let (g, of, cols) = (ground(w), me.whole(), cols_of(from));
    let s = asks_of(g, of);
    lemma_keyed_core(
        me,
        from,
        by,
        asks,
        keys,
        terms,
        w,
        p,
        core(p),
        core_at(p, at),
        rows,
        order,
        found,
        values,
        good,
        fine,
    );
    let (told, kept) = (turned_told(s, cols, asks, found), kept_told(s, cols, asks, found));
    let aggs = core(p)->Group_aggs;
    if ranges(asks).len() == 0 {
        lemma_ranges(asks);
        assert(mains(p, asks) =~= aggs);
        assert(told =~= kept) by {
            assert forall|k: int, table: Tuples, members: Seq<int>, v: Value| #[trigger]
                told(k, table, members, v) == kept(k, table, members, v) by {
                if 0 <= k < asks.len() && asks[k].function is Range {
                    assert(ranges(asks).contains(k));
                }
            }
        }
    } else {
        assert forall|j: int| 0 <= j < asks.len() implies (#[trigger] aggs[j]).name == column_of(
            asks[j].name,
        ) by {
            assert(is_ask(cols, asks[j], column_of(asks[j].name), terms[j], aggs[j]));
            reveal(is_ask);
        }
        assert forall|m: int| 0 <= m < ranges(asks).len() implies (#[trigger] aggs[asks.len()
            + m]).name == low_name(asks[ranges(asks)[m]].name) by {
            assert(is_low(asks[ranges(asks)[m]], terms[ranges(asks)[m]], aggs[asks.len() + m]));
            reveal(is_low);
        }
        super::counted_ranges::lemma_lowered_table(
            w,
            p,
            at,
            s,
            cols,
            by,
            asks,
            rows,
            values,
            found,
            by.len() == 0,
            fine,
            gives_table(w, core(p), at.part(0))->Ok_0,
        );
    }
}

/// The same where every key is read as its texts.
#[verifier::spinoff_prover]
proof fn lemma_group_node(
    me: Lowering,
    from: Table,
    by: Seq<Text>,
    asks: Seq<Asked>,
    keys: Seq<Term>,
    terms: Seq<Source>,
    w: World,
    p: means::Plan,
    at: Scope,
    rows: Tuples,
    order: spec_fn(Ground, Record) -> Seq<Value>,
    found: Seq<int>,
)
    requires
        turns_known(from.order, asks),
        order_known(names(me), from.order, order),
        from.order matches Running::By(keys) ==> in_turn(
            rows,
            ways_run(keys@),
            |row: Record| order(ground(w), row),
            opentide_semantics::env::picked(w.env, group_turn(core_at(p, at)), rows.len()),
            found,
        ) && lists_so(
            asks_of(ground(w), me.whole()),
            cols_of(from),
            asks,
            rows,
            ways_run(keys@),
            |row: Record| order(ground(w), row),
            found,
        ),
        has_plans(w, names(me)),
        me.elements() == Map::<Text, Text>::empty(),
        keyed_groups(cols_of(from), by, asks),
        keys.len() == by.len(),
        forall|k: int| 0 <= k < by.len() ==> reads_texts(me, from, #[trigger] by[k], keys[k]),
        asks_read(me, from, asks, terms),
        is_groups(from, by, asks, keys, terms, p),
        gives_table(w, *core(p)->Group_input, core_at(p, at).part(0)) == Ok::<
            Tuples,
            opentide_semantics::env::Stop,
        >(rows),
        forall|i: int|
            0 <= i < rows.len() ==> is_row(
                ground(w),
                me.whole(),
                cols_of(from),
                (#[trigger] rows[i]).row,
            ) && row_reached(asks_of(ground(w), me.whole()), cols_of(from), asks, rows[i].row),
    ensures
        ({
            let s = asks_of(ground(w), me.whole());
            gives_table(w, p, at) matches Ok(out) && is_group_table(
                rows,
                core(p)->Group_names,
                mains(p, asks),
                keys_read(s, cols_of(from), by),
                turned_told(s, cols_of(from), asks, found),
                by.len() == 0,
                is_texts(by.len()),
                out,
            )
        }),
{
    hide(is_row);
    hide(keyed_groups);
    hide(asks_read);
    hide(turned_told);
    hide(is_groups);
    hide(row_reached);
    hide(is_group_table);
    hide(ways);
    hide(all_single);
    hide(is_texts);
    hide(turns_known);
    hide(reads_texts);
    hide(cols_of);
    let (g, of, cols) = (ground(w), me.whole(), cols_of(from));
    let s = asks_of(g, of);
    let good = |row: Record| is_row(g, of, cols, row) && row_reached(s, cols, asks, row);
    let values = keys_read(s, cols, by);
    assert(cols.elements == Map::<Text, Text>::empty()) by {
        reveal(cols_of);
    }
    assert forall|here: Scope, k: int, x: means::Term|
        within(here, at) && good(here.row) && 0 <= k < by.len() && #[trigger] says_term(
            keys[k].formal(),
            x,
        ) implies #[trigger] gives(w, x, here, values(here.row)[k]) by {
        assert(reads_texts(me, from, by[k], keys[k]));
        lemma_key_gives(me, from, w, here, by, k, keys[k], x);
    }
    assert forall|row: Record| #[trigger] good(row) implies (forall|k: int|
        0 <= k < ways(values(row)).len() ==> is_texts(by.len())(#[trigger] ways(values(row))[k]))
        && ((forall|k: int| 0 <= k < by.len() ==> !known_of(cols, #[trigger] by[k]).list)
        ==> all_single(values(row))) by {
        lemma_keys_read(g, of, cols, by, row);
    }
    assert forall|k: Seq<Value>| #[trigger] is_texts(by.len())(k) implies k.len() == by.len() && (
    forall|i: int| 0 <= i < k.len() ==> is_flat(one(#[trigger] k[i]))) by {
        reveal(is_texts);
    }
    lemma_keyed_node(
        me,
        from,
        by,
        asks,
        keys,
        terms,
        w,
        p,
        at,
        rows,
        order,
        found,
        values,
        good,
        is_texts(by.len()),
    );
}

/// The rows that it gives are those of the groups, and rows that an expression may be asked of.
#[verifier::spinoff_prover]
proof fn lemma_group_rows(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    aggs: Seq<means::Aggregate>,
    after: Layout,
    before: Seq<Record>,
    rows: Tuples,
    groups: Seq<Group>,
    out: Tuples,
)
    requires
        keyed_groups(cols, by, asks),
        grouped_cols(cols, by, asks, after),
        cols.elements == Map::<Text, Text>::empty(),
        aggs.len() == asks.len(),
        forall|j: int| 0 <= j < asks.len() ==> (#[trigger] aggs[j]).name == column_of(asks[j].name),
        out.len() == groups.len(),
        ({
            let s = asks_of(g, of);
            &&& groups_so(rows, by.len(), keys_read(s, cols, by), groups)
            &&& few_texts(s, cols, asks, before)
            &&& before.to_multiset() == rows_in_turn(rows).to_multiset()
            &&& forall|k: int|
                0 <= k < groups.len() ==> is_group_row(
                    rows,
                    columns_of(by),
                    aggs,
                    asks_told(s, cols, asks),
                    groups[k],
                    (#[trigger] out[k]).row,
                )
        }),
    ensures
        are_out(asks_of(g, of), cols, by, asks, rows, groups, rows_in_turn(out)),
        forall|k: int| 0 <= k < out.len() ==> is_row(g, of, after, (#[trigger] out[k]).row),
{
    hide(is_row);
    hide(keyed_groups);
    hide(grouped_cols);
    hide(is_group_row);
    hide(is_row_of_group);
    hide(groups_so);
    hide(few_texts);
    hide(texts_found);
    hide(rows_at);
    let s = asks_of(g, of);
    let there = rows_in_turn(out);
    assert forall|k: int| 0 <= k < groups.len() implies {
        &&& has_said(s, cols, by, asks, rows, #[trigger] groups[k], there[k])
        &&& is_row(g, of, after, there[k])
    } by {
        super::counted_table::lemma_group_fits(
            s,
            cols,
            by,
            asks,
            rows,
            before,
            keys_read(s, cols, by),
            groups,
            k,
        );
        assert(there[k] == out[k].row);
        let said = lemma_row_of_group(s, cols, by, asks, aggs, rows, groups[k], out[k].row);
        let most = |j: int| texts_found(s, cols, rows_at(rows, groups[k].rows), asks[j].of).len();
        reveal(is_row_of_group);
        assert forall|j: int| 0 <= j < asks.len() implies well(
            cols,
            asks[j],
            #[trigger] said[j],
            most(j),
        ) && most(j) <= most_values() by {
            assert(asks_told(s, cols, asks)(j, rows, groups[k].rows, said[j]));
            assert(asks[j] == asks[j]);
        }
        assert(is_row_of_group(s, cols, by, asks, rows, groups[k], there[k], said));
        lemma_out_row(
            g,
            of,
            cols,
            by,
            asks,
            after,
            there[k],
            key_texts(groups[k].values),
            said,
            most,
        );
    }
    assert(there.len() == groups.len());
    assert(are_out(s, cols, by, asks, rows, groups, there));
    assert forall|k: int| 0 <= k < out.len() implies is_row(
        g,
        of,
        after,
        (#[trigger] out[k]).row,
    ) by {
        assert(groups[k] == groups[k]);
        assert(there[k] == out[k].row);
    }
}

// ---- The flow
/// What the table after is: for one that is allowed before it, Splunk's groups of it.
pub(in crate::spl) open spec fn groups_of(
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, after: Flow|
        exists|before: Flow| #[trigger]
            may(g, before) && before.cols == cols && grouped(
                asks_of(g, of),
                cols,
                before.rows,
                cells_of(asks_of(g, of), cols, by),
                by,
                asks,
                How { all: false, once: false, chart: false },
                after,
            ) && are_shaped(by, asks, after.rows) && (by.len() > 0 ==> are_steady(
                asks_of(g, of),
                cols,
                by,
                asks,
                before.rows,
                after.rows,
            ))
}

/// Whether each of some rows has one whole number where an aggregate reads.
pub(in crate::spl) open spec fn every_has(
    s: Searched,
    cols: Layout,
    rows: Seq<Record>,
    of: Of,
    x: int,
) -> bool {
    forall|i: int|
        0 <= i < rows.len() ==> values_of(read_of(s, cols, #[trigger] rows[i], of)) == seq![
            Value::Int(x),
        ]
}

/// Whether a row has these texts in the columns of the keys.
pub(in crate::spl) open spec fn keyed_so(by: Seq<Text>, k: Seq<Text>, row: Record) -> bool {
    &&& k.len() == by.len()
    &&& forall|t: int|
        0 <= t < by.len() ==> at_name(row, column_of(#[trigger] by[t])) == Value::Str(k[t])
}

/// Whether the greatest of one whole number in every row of a group is that.
pub(in crate::spl) open spec fn are_steady(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    before: Seq<Record>,
    rows: Seq<Record>,
) -> bool {
    forall|i: int, j: int, k: Seq<Text>, x: int|
        #![trigger keyed_so(by, k, rows[i]), every_has(s, cols, members(before, cells_of(s, cols, by), k, false), asks[j].of, x)]
        0 <= i < rows.len() && 0 <= j < asks.len() && asks[j].function is Greatest && keyed_so(
            by,
            k,
            rows[i],
        ) && every_has(s, cols, members(before, cells_of(s, cols, by), k, false), asks[j].of, x)
            ==> at_name(rows[i], column_of(asks[j].name)) == Value::Int(x)
}

/// What is read of such rows.
pub(in crate::spl) proof fn lemma_every_held(
    s: Searched,
    cols: Layout,
    rows: Seq<Record>,
    of: Of,
    x: int,
)
    requires
        every_has(s, cols, rows, of, x),
    ensures
        held_in(s, cols, rows, of).len() == rows.len(),
        forall|i: int|
            0 <= i < rows.len() ==> #[trigger] held_in(s, cols, rows, of)[i] == Value::Int(x),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let front = rows.drop_last();
        assert forall|i: int| 0 <= i < front.len() implies values_of(
            read_of(s, cols, #[trigger] front[i], of),
        ) == seq![Value::Int(x)] by {
            assert(front[i] == rows[i]);
        }
        lemma_every_held(s, cols, front, of, x);
        assert(rows.last() == rows[rows.len() - 1]);
    }
}

/// The same rows in another order have it too.
#[verifier::spinoff_prover]
proof fn lemma_some_have(
    s: Searched,
    cols: Layout,
    before: Seq<Record>,
    some: Seq<Record>,
    of: Of,
    x: int,
)
    requires
        before.to_multiset() == some.to_multiset(),
        every_has(s, cols, before, of, x),
    ensures
        every_has(s, cols, some, of, x),
{
    hide(read_of);
    hide(values_of);
    some.to_multiset_ensures();
    before.to_multiset_ensures();
    assert forall|k: int| 0 <= k < some.len() implies values_of(
        read_of(s, cols, #[trigger] some[k], of),
    ) == seq![Value::Int(x)] by {
        assert(some.contains(some[k]));
        assert(some.to_multiset().count(some[k]) > 0);
        assert(before.contains(some[k]));
        let n = choose|n: int| 0 <= n < before.len() && before[n] == some[k];
        assert(before[n] == some[k]);
    }
}

/// The rows of the node are so.
#[verifier::spinoff_prover]
proof fn lemma_steady(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    before: Seq<Record>,
    rows: Tuples,
    values: spec_fn(Record) -> Seq<Value>,
    groups: Seq<Group>,
    out: Tuples,
    found: Seq<int>,
)
    requires
        by.len() > 0,
        rows_textual(s, cols, by, rows, values),
        groups_so(rows, by.len(), values, groups),
        before.to_multiset() == rows_in_turn(rows).to_multiset(),
        are_out(s, cols, by, asks, rows, groups, rows_in_turn(out)),
        is_order(found, out.len()),
    ensures
        are_steady(s, cols, by, asks, before, crate::told::arranged::arranged(out, found)),
{
    hide(is_plain_row);
    hide(held_in);
    hide(read_of);
    hide(values_of);
    hide(every_has);
    hide(groups_so);
    hide(meaning::stages::statistics::gives);
    hide(well);
    let all = crate::told::arranged::arranged(out, found);
    let table = rows_in_turn(rows);
    assert forall|i: int, j: int, k: Seq<Text>, x: int|
        #![trigger keyed_so(by, k, all[i]), every_has(s, cols, members(before, cells_of(s, cols, by), k, false), asks[j].of, x)]
        0 <= i < all.len() && 0 <= j < asks.len() && asks[j].function is Greatest && keyed_so(
            by,
            k,
            all[i],
        ) && every_has(
            s,
            cols,
            members(before, cells_of(s, cols, by), k, false),
            asks[j].of,
            x,
        ) implies at_name(all[i], column_of(asks[j].name)) == Value::Int(x) by {
        let g = found[i];
        let row = rows_in_turn(out)[g];
        assert(row == all[i]);
        assert(has_said(s, cols, by, asks, rows, groups[g], row));
        let said = choose|said: Seq<Value>|
            is_row_of_group(s, cols, by, asks, rows, groups[g], row, said);
        assert(asks_told(s, cols, asks)(j, rows, groups[g].rows, said[j]));
        let of = asks[j].of;
        let some = rows_at(rows, groups[g].rows);
        assert(groups[g].rows.len() > 0 && forall|t: int|
            0 <= t < groups[g].rows.len() ==> 0 <= #[trigger] groups[g].rows[t] < rows.len()) by {
            reveal(groups_so);
            crate::told::repeated::lemma_rows_within(
                crate::told::repeated::ways_of(rows, values),
                rows.len(),
                opentide_semantics::keys::as_keys(groups[g].values),
            );
        }
        let texts = key_texts(groups[g].values);
        lemma_of_group(s, cols, by, asks, rows, values, groups, g, before, row, said, k);
        lemma_some_have(s, cols, members(before, cells_of(s, cols, by), k, false), some, of, x);
        lemma_every_held(s, cols, some, of, x);
        let held = held_in(s, cols, some, of);
        assert(held.contains(said[j]));
        assert(said[j] == Value::Int(x));
        lemma_reads_itself(row, column_of(asks[j].name));
    }
}

/// The rows of a group are those of the texts that stand in its row.
#[verifier::spinoff_prover]
proof fn lemma_of_group(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    rows: Tuples,
    values: spec_fn(Record) -> Seq<Value>,
    groups: Seq<Group>,
    g: int,
    before: Seq<Record>,
    row: Record,
    said: Seq<Value>,
    k: Seq<Text>,
)
    requires
        rows_textual(s, cols, by, rows, values),
        groups_so(rows, by.len(), values, groups),
        0 <= g < groups.len(),
        before.to_multiset() == rows_in_turn(rows).to_multiset(),
        is_row_of_group(s, cols, by, asks, rows, groups[g], row, said),
        keyed_so(by, k, row),
    ensures
        members(before, cells_of(s, cols, by), k, false).to_multiset() == rows_at(
            rows,
            groups[g].rows,
        ).to_multiset(),
{
    hide(is_plain_row);
    hide(members);
    hide(rows_textual);
    hide(groups_so);
    let texts = key_texts(groups[g].values);
    super::counted_table::lemma_group_members(s, cols, by, rows, values, groups, g);
    super::counted_rows::lemma_members_bag(
        before,
        rows_in_turn(rows),
        cells_of(s, cols, by),
        texts,
    );
    assert forall|t: int| 0 <= t < by.len() implies k[t] == #[trigger] texts[t] by {
        assert(at_name(row, column_of(by[t])) == Value::Str(k[t]));
        lemma_reads_itself(row, column_of(by[t]));
    }
    assert(k =~= texts);
}

/// Whether the keys of some rows are texts, and what counts a whole number.
pub(in crate::spl) open spec fn are_shaped(
    by: Seq<Text>,
    asks: Seq<Asked>,
    rows: Seq<Record>,
) -> bool {
    &&& forall|i: int, k: int|
        0 <= i < rows.len() && 0 <= k < by.len() ==> at_name(
            #[trigger] rows[i],
            column_of(#[trigger] by[k]),
        ) is Str
    &&& forall|i: int, j: int|
        0 <= i < rows.len() && 0 <= j < asks.len() && counts_always(asks[j].function) ==> at_name(
            #[trigger] rows[i],
            column_of((#[trigger] asks[j]).name),
        ) is Int
}

/// The rows of the node are so.
#[verifier::spinoff_prover]
proof fn lemma_shaped(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    rows: Tuples,
    groups: Seq<Group>,
    out: Tuples,
    found: Seq<int>,
)
    requires
        are_out(s, cols, by, asks, rows, groups, rows_in_turn(out)),
        is_order(found, out.len()),
    ensures
        are_shaped(by, asks, crate::told::arranged::arranged(out, found)),
{
    hide(is_plain_row);
    let all = crate::told::arranged::arranged(out, found);
    assert forall|i: int| 0 <= i < all.len() implies {
        &&& forall|k: int|
            0 <= k < by.len() ==> at_name(#[trigger] all[i], column_of(#[trigger] by[k])) is Str
        &&& forall|j: int|
            0 <= j < asks.len() && counts_always(asks[j].function) ==> at_name(
                all[i],
                column_of((#[trigger] asks[j]).name),
            ) is Int
    } by {
        let g = found[i];
        let row = rows_in_turn(out)[g];
        assert(row == all[i]);
        assert(has_said(s, cols, by, asks, rows, groups[g], row));
        let said = choose|said: Seq<Value>|
            is_row_of_group(s, cols, by, asks, rows, groups[g], row, said);
        assert forall|k: int| 0 <= k < by.len() implies at_name(
            row,
            column_of(#[trigger] by[k]),
        ) is Str by {
            lemma_reads_itself(row, column_of(by[k]));
        }
        assert forall|j: int|
            0 <= j < asks.len() && counts_always(asks[j].function) implies at_name(
            row,
            column_of((#[trigger] asks[j]).name),
        ) is Int by {
            lemma_reads_itself(row, column_of(asks[j].name));
            assert(asks_told(s, cols, asks)(j, rows, groups[g].rows, said[j]));
        }
    }
}

/// Whether no table that is allowed has more texts than can be counted, and each is ready to be
/// summed.
pub(in crate::spl) open spec fn all_few(
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    may: spec_fn(Ground, Flow) -> bool,
) -> bool {
    &&& lists_settled(of, cols, asks, may)
    &&& forall|g: Ground, f: Flow| #[trigger]
        may(g, f) && f.cols == cols ==> few_texts(asks_of(g, of), cols, asks, f.rows) && all_ready(
            asks_of(g, of),
            cols,
            by,
            asks,
            f.rows,
        ) && rows_reached(asks_of(g, of), cols, asks, f.rows)
}

/// One order of the rows of the node.
#[verifier::spinoff_prover]
proof fn lemma_ordered_groups(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    after: Layout,
    order: Running,
    before: Seq<Record>,
    rows: Tuples,
    groups: Seq<Group>,
    out: Tuples,
    found: Seq<int>,
    new: spec_fn(Ground, Record) -> Seq<Value>,
)
    requires
        keyed_groups(cols, by, asks),
        grouped_cols(cols, by, asks, after),
        cols.elements == Map::<Text, Text>::empty(),
        runs_by(order, by),
        forall|g: Ground, row: Record| #[trigger] new(g, row) == key_values(by)(row),
        forall|i: int| 0 <= i < rows.len() ==> is_row(g, of, cols, (#[trigger] rows[i]).row),
        out.len() == groups.len(),
        may_run(g, order, new, out, found),
        ({
            let s = asks_of(g, of);
            &&& groups_so(rows, by.len(), keys_read(s, cols, by), groups)
            &&& few_texts(s, cols, asks, before)
            &&& all_ready(s, cols, by, asks, before)
            &&& before.to_multiset() == rows_in_turn(rows).to_multiset()
            &&& are_out(s, cols, by, asks, rows, groups, rows_in_turn(out))
            &&& super::counted_table::ends_out(s, cols, by, asks, before, groups, rows_in_turn(out))
        }),
    ensures
        grouped(
            asks_of(g, of),
            cols,
            before,
            cells_of(asks_of(g, of), cols, by),
            by,
            asks,
            How { all: false, once: false, chart: false },
            flow_in(after, out, found),
        ),
{
    hide(is_row);
    hide(keyed_groups);
    hide(grouped_cols);
    hide(groups_so);
    hide(few_texts);
    hide(all_ready);
    hide(are_out);
    hide(grouped);
    let s = asks_of(g, of);
    let keys = run_keys(order);
    assert(ways_run(keys) =~= upwards(by.len()));
    assert(is_sorted(out, found, upwards(by.len()), key_values(by))) by {
        let read = |row: Record| new(g, row);
        assert(is_sorted(out, found, upwards(by.len()), read));
        assert forall|row: Record| #[trigger] key_values(by)(row) == read(row) by {
            assert(new(g, row) == key_values(by)(row));
        }
    }
    assert(rows_textual(s, cols, by, rows, keys_read(s, cols, by))) by {
        assert forall|i: int| 0 <= i < rows.len() implies all_textual(
            cells_of(s, cols, by)((#[trigger] rows[i]).row),
            keys_read(s, cols, by)(rows[i].row),
        ) by {
            lemma_keys_read(g, of, cols, by, rows[i].row);
        }
    }
    lemma_grouped(
        s,
        cols,
        by,
        asks,
        before,
        flow_in(after, out, found),
        rows,
        keys_read(s, cols, by),
        groups,
        out,
        found,
    );
}

/// A table that is allowed in one order of the rows: where the order is known, in the one that has
/// those that tie as the engine picks them at `turn`.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_a_turn(
    w: World,
    turn: opentide_semantics::env::Site,
    of: Whole,
    cols: Layout,
    order: Running,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    may: spec_fn(Ground, Flow) -> bool,
    rows: Tuples,
) -> (found: Seq<int>)
    requires
        flowing(ground(w), of, cols, order, values, may, rows),
    ensures
        may_run(ground(w), order, values, rows, found),
        may(ground(w), flow_in(cols, rows, found)),
        order matches Running::By(keys) ==> in_turn(
            rows,
            ways_run(keys@),
            |row: Record| values(ground(w), row),
            opentide_semantics::env::picked(w.env, turn, rows.len()),
            found,
        ),
{
    let g = ground(w);
    if let Running::By(keys) = order {
        let mine = |row: Record| values(g, row);
        let found = lemma_turn_order(w.env, turn, rows, ways_run(keys@), mine);
        assert(may_run(g, order, values, rows, found));
        found
    } else {
        lemma_a_flow(g, of, cols, order, values, may, rows)
    }
}

/// The rows that tie in the order of the table have the same value of each listed field.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_lists(
    g: Ground,
    of: Whole,
    cols: Layout,
    order: Running,
    by: Seq<Text>,
    asks: Seq<Asked>,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    may: spec_fn(Ground, Flow) -> bool,
    rows: Tuples,
    found: Seq<int>,
)
    requires
        flowing(g, of, cols, order, values, may, rows),
        may_run(g, order, values, rows, found),
        lists_settled(of, cols, asks, may),
        keyed_groups(cols, by, asks),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        order matches Running::By(keys) ==> lists_so(
            asks_of(g, of),
            cols,
            asks,
            rows,
            ways_run(keys@),
            |row: Record| values(g, row),
            found,
        ),
{
    hide(is_row);
    hide(is_told);
    hide(lists_settled);
    if let Running::By(keys) = order {
        let s = asks_of(g, of);
        assert forall|j: int|
            0 <= j < asks.len() && (
            #[trigger] asks[j]).function is List implies super::counted_lists::ties_alike(
            s,
            cols,
            asks[j].of,
            rows,
            ways_run(keys@),
            |row: Record| values(g, row),
        ) by {
            assert(is_listed(cols, asks[j])) by {
                reveal(is_told);
            }
            let name = asks[j].of->Field_0;
            assert forall|i: int| 0 <= i < rows.len() implies values_of(
                read_of(s, cols, (#[trigger] rows[i]).row, asks[j].of),
            ).len() <= 1 by {
                lemma_field_held(g, of, cols, rows[i].row, name);
            }
            lemma_ties_alike(g, of, cols, order, values, may, asks, rows, found, j);
        }
    }
}

/// A table that is grouped so says what Splunk gives of each table before it.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_groups_flow(
    me: Lowering,
    from: Table,
    to: Table,
    by: Seq<Text>,
    asks: Seq<Asked>,
    keys: Seq<Term>,
    terms: Seq<Source>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        turns_known(from.order, asks),
        told_groups(cols_of(from), by, asks),
        grouped_cols(cols_of(from), by, asks, cols_of(to)),
        all_few(me.whole(), cols_of(from), by, asks, may),
        runs_by(to.order, by),
        keys.len() == by.len(),
        forall|k: int| 0 <= k < by.len() ==> reads_texts(me, from, #[trigger] by[k], keys[k]),
        asks_read(me, from, asks, terms),
        forall|p: means::Plan| #[trigger]
            says_plan(to.plan.formal(), p) ==> is_groups(from, by, asks, keys, terms, p),
    ensures
        flows(me, to, groups_of(me.whole(), cols_of(from), by, asks, may)),
{
    hide(is_row);
    hide(keyed_groups);
    hide(grouped_cols);
    hide(few_texts);
    hide(all_ready);
    hide(grouped);
    hide(asks_read);
    hide(is_ask);
    hide(order_known);
    hide(cols_of);
    hide(turned_told);
    hide(turns_known);
    reveal(flows);
    let (of, cols, all, after) = (me.whole(), cols_of(from), names(me), cols_of(to));
    let more = groups_of(of, cols, by, asks, may);
    assert(cols.elements == Map::<Text, Text>::empty()) by {
        reveal(cols_of);
    }
    let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(all, from.order, values) && table_of(
            from.plan.formal(),
            all,
            as_told(of, cols, from.order, values, may),
        );
    let told = as_told(of, cols, from.order, values, may);
    let new = |g: Ground, row: Record| key_values(by)(row);
    lemma_by_known(all, to.order, by, new);
    let next = as_told(of, after, to.order, new, more);
    assert(table_of(to.plan.formal(), all, next)) by {
        reveal(table_of);
        assert forall|w: World, p: means::Plan, at: Scope|
            has_plans(w, all) && #[trigger] says_plan(to.plan.formal(), p) implies (
        #[trigger] gives_table(w, p, at) matches Ok(rows) && next(ground(w), rows)) by {
            let g = ground(w);
            assert(is_groups(from, by, asks, keys, terms, p));
            let input = *core(p)->Group_input;
            let there = core_at(p, at);
            lemma_table_of(w, from.plan.formal(), input, there.part(0), all, told);
            let rows = gives_table(w, input, there.part(0))->Ok_0;
            assert(flowing(g, of, cols, from.order, values, may, rows));
            let found = lemma_a_turn(w, group_turn(there), of, cols, from.order, values, may, rows);
            lemma_arranged_bag(rows, found);
            lemma_reached_bag(asks_of(g, of), cols, asks, flow_in(cols, rows, found).rows, rows);
            lemma_lists(g, of, cols, from.order, by, asks, values, may, rows, found);
            lemma_group_node(me, from, by, asks, keys, terms, w, p, at, rows, values, found);
            let out = gives_table(w, p, at)->Ok_0;
            assert forall|j: int| 0 <= j < asks.len() implies (#[trigger] mains(p, asks)[j]).name
                == column_of(asks[j].name) by {
                assert(mains(p, asks)[j] == core(p)->Group_aggs[j]);
                assert(is_ask(
                    cols,
                    asks[j],
                    column_of(asks[j].name),
                    terms[j],
                    core(p)->Group_aggs[j],
                ));
                reveal(is_ask);
            }
            lemma_groups_flowing(
                g,
                of,
                cols,
                by,
                asks,
                mains(p, asks),
                after,
                from.order,
                values,
                to.order,
                new,
                may,
                rows,
                out,
                found,
            );
        }
    }
}

/// The rows of the node are those of their groups, with the ends of the table in the order.
#[verifier::spinoff_prover]
proof fn lemma_turned_rows(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    aggs: Seq<means::Aggregate>,
    rows: Tuples,
    groups: Seq<Group>,
    out: Tuples,
    found: Seq<int>,
)
    requires
        keyed_groups(cols, by, asks),
        cols.elements == Map::<Text, Text>::empty(),
        aggs.len() == asks.len(),
        forall|j: int| 0 <= j < asks.len() ==> (#[trigger] aggs[j]).name == column_of(asks[j].name),
        forall|i: int| 0 <= i < rows.len() ==> is_row(g, of, cols, (#[trigger] rows[i]).row),
        is_order(found, rows.len()),
        out.len() == groups.len(),
        groups_so(rows, by.len(), keys_read(asks_of(g, of), cols, by), groups),
        forall|k: int|
            0 <= k < groups.len() ==> is_group_row(
                rows,
                columns_of(by),
                aggs,
                turned_told(asks_of(g, of), cols, asks, found),
                groups[k],
                (#[trigger] out[k]).row,
            ),
    ensures
        forall|k: int|
            0 <= k < groups.len() ==> is_group_row(
                rows,
                columns_of(by),
                aggs,
                asks_told(asks_of(g, of), cols, asks),
                groups[k],
                (#[trigger] out[k]).row,
            ),
        super::counted_table::ends_out(
            asks_of(g, of),
            cols,
            by,
            asks,
            flow_in(cols, rows, found).rows,
            groups,
            rows_in_turn(out),
        ),
{
    hide(is_row);
    hide(keyed_groups);
    hide(is_group_row);
    hide(turned_told);
    hide(super::counted_table::in_its_order);
    hide(meaning::stages::statistics::members);
    let s = asks_of(g, of);
    let values = keys_read(s, cols, by);
    assert(rows_textual(s, cols, by, rows, values)) by {
        assert forall|i: int| 0 <= i < rows.len() implies all_textual(
            cells_of(s, cols, by)((#[trigger] rows[i]).row),
            values(rows[i].row),
        ) by {
            lemma_keys_read(g, of, cols, by, rows[i].row);
        }
    }
    let there = rows_in_turn(out);
    assert forall|k: int| 0 <= k < groups.len() implies {
        &&& is_group_row(
            rows,
            columns_of(by),
            aggs,
            asks_told(s, cols, asks),
            #[trigger] groups[k],
            out[k].row,
        )
        &&& forall|j: int|
            0 <= j < asks.len() && by_order(asks[j].function)
                ==> super::counted_table::in_its_order(
                s,
                cols,
                meaning::stages::statistics::members(
                    flow_in(cols, rows, found).rows,
                    cells_of(s, cols, by),
                    key_texts(groups[k].values),
                    false,
                ),
                asks[j],
                at_name(there[k], column_of((#[trigger] asks[j]).name)),
            )
    } by {
        assert(out[k] == out[k] && there[k] == out[k].row);
        super::counted_table::lemma_turned_row(
            s,
            cols,
            by,
            asks,
            aggs,
            rows,
            values,
            found,
            groups[k],
            out[k].row,
        );
    }
    assert forall|k: int| 0 <= k < groups.len() implies is_group_row(
        rows,
        columns_of(by),
        aggs,
        asks_told(s, cols, asks),
        groups[k],
        (#[trigger] out[k]).row,
    ) by {
        assert(groups[k] == groups[k]);
    }
    reveal(super::counted_table::ends_out);
}

/// The rows of the node are such a table's in every order that its keys allow.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_groups_flowing(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    aggs: Seq<means::Aggregate>,
    after: Layout,
    was: Running,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    order: Running,
    new: spec_fn(Ground, Record) -> Seq<Value>,
    may: spec_fn(Ground, Flow) -> bool,
    rows: Tuples,
    out: Tuples,
    found: Seq<int>,
)
    requires
        is_order(found, rows.len()),
        may(g, flow_in(cols, rows, found)),
        keyed_groups(cols, by, asks),
        grouped_cols(cols, by, asks, after),
        cols.elements == Map::<Text, Text>::empty(),
        aggs.len() == asks.len(),
        forall|j: int| 0 <= j < asks.len() ==> (#[trigger] aggs[j]).name == column_of(asks[j].name),
        all_few(of, cols, by, asks, may),
        runs_by(order, by),
        forall|g: Ground, row: Record| #[trigger] new(g, row) == key_values(by)(row),
        flowing(g, of, cols, was, values, may, rows),
        is_group_table(
            rows,
            columns_of(by),
            aggs,
            keys_read(asks_of(g, of), cols, by),
            turned_told(asks_of(g, of), cols, asks, found),
            by.len() == 0,
            is_texts(by.len()),
            out,
        ),
    ensures
        flowing(g, of, after, order, new, groups_of(of, cols, by, asks, may), out),
{
    hide(is_row);
    hide(keyed_groups);
    hide(grouped_cols);
    hide(few_texts);
    hide(all_ready);
    hide(are_out);
    hide(grouped);
    hide(is_group_row);
    hide(turned_told);
    let s = asks_of(g, of);
    let before = flow_in(cols, rows, found);
    lemma_arranged_bag(rows, found);
    assert(may(g, before) && before.cols == cols);
    let groups = choose|groups: Seq<Group>|
        #![trigger groups.len()]
        {
            &&& out.len() == groups.len()
            &&& if rows.len() == 0 && columns_of(by).len() == 0 && by.len() == 0 {
                groups == seq![Group { values: Seq::empty(), rows: Seq::empty() }]
            } else {
                crate::told::repeated::are_groups(
                    groups,
                    |k: Seq<Key>|
                        crate::told::repeated::rows_of(
                            crate::told::repeated::ways_of(rows, keys_read(s, cols, by)),
                            rows.len(),
                            k,
                        ),
                    is_texts(by.len()),
                )
            }
            &&& forall|k: int|
                0 <= k < groups.len() ==> is_group_row(
                    rows,
                    columns_of(by),
                    aggs,
                    turned_told(s, cols, asks, found),
                    groups[k],
                    (#[trigger] out[k]).row,
                )
        };
    assert(groups_so(rows, by.len(), keys_read(s, cols, by), groups));
    lemma_turned_rows(g, of, cols, by, asks, aggs, rows, groups, out, found);
    lemma_group_rows(g, of, cols, by, asks, aggs, after, before.rows, rows, groups, out);
    let more = groups_of(of, cols, by, asks, may);
    assert forall|found: Seq<int>| #[trigger] may_run(g, order, new, out, found) implies more(
        g,
        flow_in(after, out, found),
    ) by {
        lemma_ordered_groups(
            g,
            of,
            cols,
            by,
            asks,
            after,
            order,
            before.rows,
            rows,
            groups,
            out,
            found,
            new,
        );
        lemma_shaped(s, cols, by, asks, rows, groups, out, found);
        if by.len() > 0 {
            let values = keys_read(s, cols, by);
            assert(rows_textual(s, cols, by, rows, values)) by {
                assert forall|i: int| 0 <= i < rows.len() implies all_textual(
                    cells_of(s, cols, by)((#[trigger] rows[i]).row),
                    values(rows[i].row),
                ) by {
                    lemma_keys_read(g, of, cols, by, rows[i].row);
                }
            }
            lemma_steady(s, cols, by, asks, before.rows, rows, values, groups, out, found);
        }
    }
}

} // verus!
