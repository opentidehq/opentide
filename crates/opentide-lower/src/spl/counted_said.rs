//! The table that `stats` gives, as the module has it and as Splunk does.
//!
//! What is said of it ([`told_groups`]), and that the cells of one group are what the meaning's
//! `gives` allows. [`counted_table`](super::counted_table) has the rows together.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Stop, Table as Tuples, as_map, is_order};
use opentide_semantics::keys::{Group, as_keys, with_ints};
use opentide_semantics::meaning::{World, agg as meant_agg};
use opentide_semantics::module as means;
use opentide_semantics::value::{
    Key, Order, Record, Text, Value, column, key, keys, listed, one, over, own, texts, then, with,
};
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

use super::cells::{
    cell, is_plain_row, lemma_column_of, lemma_one_twice, lemma_reads_itself, lemma_shown,
    lemma_time_names, lemma_written,
};
#[cfg(verus_keep_ghost)]
use super::counted_amounts::small_numbers;
use super::counted_ends::{
    as_ended, by_time, end_column, end_well, has_time, lemma_ended_told, reads_ends,
};
use super::counted_gives::{
    is_unordered, lemma_counted, lemma_distinct, lemma_gives_bag, lemma_held_flat, lemma_set_of,
    some_texts,
};
use super::counted_lists::{is_listed, is_single, list_well};
use super::counted_range::is_ranged;
use super::counted_rows::{
    a_text, all_textual, is_texts, lemma_arranged_bag, lemma_members_bag, lemma_no_key_members,
    lemma_same_members, lemma_ways_texts, rows_in_turn, textual,
};
use super::counted_shares::is_shared;
use super::counted_spreads::{as_spread, is_spread, lemma_spread};
use super::counted_sums::{
    are_bare, are_unclocked, is_ready, lemma_averaged, lemma_numbers_add, lemma_outermost,
    lemma_summed,
};
use super::counted_tests::{holds_of, is_told_test, lemma_tested_told};
use super::counted_turns::{by_order, by_turn, is_turned};
use super::flows::{asks_of, is_row};
use super::held::{Whole, is_flat, laid_out};
use super::meaning::stages::rows::{at as at_name, field_of, shown};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::unblanked;
use super::meaning::stages::statistics::{
    Asked, Function, How, Of, all_groups, asks_honest, cells_of, gives as gives_of, grouped,
    groups_layout, groups_order, has_all, has_keys, held_in, keys_said, known_read, members,
    names_of, numbers_in, only_has, read_of, texts_in, values_of,
};
use super::meaning::stages::{Flow, Searched, on_row};
use super::meaning::{Layout, column_of, is_time, known_of, place_of};
use super::table::{Clock, Column, Kind};
use crate::told::arranged::{arranged, lemma_order_has};
use crate::told::groups::key_columns;
use crate::told::plans::Ground;
use crate::told::repeated::{
    Told, all_in, are_groups, by_value, is_bag, is_group_row, is_group_table, is_there,
    lemma_aggregate_of, pieces, read_of as read_by, rows_of, those_of, ways, ways_of,
};
use crate::told::rows::{is_sorted, stands, within};
use crate::told::{gives, worth};

verus! {

// ---- What is asked
/// Whether an aggregate is of a kind that is proved: `count`, and `count`, `dc`, `values`, `sum`,
/// `avg`, `min` and `max` of a field.
pub(in crate::spl) open spec fn is_simple(a: Asked) -> bool {
    match a.function {
        Function::Count => true,
        Function::Distinct | Function::Values => a.of is Field,
        Function::Sum | Function::Mean | Function::Least | Function::Greatest => a.of is Field,
        Function::Deviation(_) | Function::Variance(_) => a.of is Field,
        Function::Earliest | Function::Latest => a.of is Field,
        _ => false,
    }
}

/// Whether an aggregate reads the values as they are, and not their texts.
pub(in crate::spl) open spec fn is_raw(f: Function) -> bool {
    f is Count || f is Least || f is Greatest
}

/// Whether an aggregate reads the numbers of the values, a text without the blanks around it.
pub(in crate::spl) open spec fn adds(f: Function) -> bool {
    f is Sum || f is Mean || is_spread(f) || f is Percentile
}

/// Whether an aggregate is proved of these columns: a time has no sum and no mean here, and the
/// least and the greatest are of times or of numbers.
pub(in crate::spl) open spec fn is_told(cols: Layout, a: Asked) -> bool {
    let kind = known_read(cols, a.of).kind;
    &&& is_simple(a)
    &&& a.function is Sum || a.function is Mean || is_spread(a.function) ==> !(kind is Time)
    &&& a.function is Least || a.function is Greatest ==> kind is Time || kind is Num
    &&& by_time(a.function) ==> has_time(cols)
    &&& a.of matches Of::Says(e) ==> is_told_test(cols, e)
}

/// Whether an aggregate of a `stats` is proved: one that reads no order of the rows, as a
/// percentile ([`is_shared`]) and `range` ([`is_ranged`]) do not, or one that
/// goes by the order of the table, which [`turns_known`](super::counted_turns::turns_known) asks
/// for.
pub(in crate::spl) open spec fn is_said(cols: Layout, a: Asked) -> bool {
    is_told(cols, a) || is_turned(a) || is_listed(cols, a) || is_shared(cols, a) || is_ranged(
        cols,
        a,
    )
}

/// Whether the keys and the aggregates of a table are such that it is proved: without keys one
/// aggregate counts.
pub(in crate::spl) open spec fn keyed_groups(
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
) -> bool {
    &&& keys_said(by)
    &&& names_of(asks).no_duplicates()
    &&& forall|j: int|
        0 <= j < asks.len() ==> is_said(cols, #[trigger] asks[j]) && !by.contains(asks[j].name)
    &&& by.len() == 0 ==> exists|j: int|
        0 <= j < asks.len() && counts_always((#[trigger] asks[j]).function)
}

/// Whether one of the keys is a time.
pub(in crate::spl) open spec fn has_clock(cols: Layout, by: Seq<Text>) -> bool {
    exists|i: int| 0 <= i < by.len() && known_of(cols, #[trigger] by[i]).kind is Time
}

/// Whether they are so and no key is a time.
pub(in crate::spl) open spec fn told_groups(cols: Layout, by: Seq<Text>, asks: Seq<Asked>) -> bool {
    &&& keyed_groups(cols, by, asks)
    &&& forall|i: int| 0 <= i < by.len() ==> !(known_of(cols, #[trigger] by[i]).kind is Time)
}

/// Whether the aggregates are proved beside these keys, each under a name of its own.
pub(in crate::spl) open spec fn told_asks(cols: Layout, by: Seq<Text>, asks: Seq<Asked>) -> bool {
    &&& names_of(asks).no_duplicates()
    &&& forall|j: int|
        0 <= j < asks.len() ==> is_told(cols, #[trigger] asks[j]) && !by.contains(asks[j].name)
}

/// The same where one may go by the order of the table.
pub(in crate::spl) open spec fn said_asks(cols: Layout, by: Seq<Text>, asks: Seq<Asked>) -> bool {
    &&& names_of(asks).no_duplicates()
    &&& forall|j: int|
        0 <= j < asks.len() ==> is_said(cols, #[trigger] asks[j]) && !by.contains(asks[j].name)
}

/// Whether a function gives a number of no value too.
pub(in crate::spl) open spec fn counts_always(f: Function) -> bool {
    f is Count || f is Distinct
}

/// What is known of a key's column.
pub(in crate::spl) open spec fn key_column(was: Column) -> Column {
    Column {
        kind: if was.kind is Str {
            Kind::Str
        } else {
            Kind::Text
        },
        list: false,
        evaluated: was.evaluated,
    }
}

/// What is known of a key's column where a time stays one.
pub(in crate::spl) open spec fn clock_column(was: Column) -> Column {
    if was.kind is Time {
        Column { kind: Kind::Time, list: false, evaluated: was.evaluated }
    } else {
        key_column(was)
    }
}

/// What is known of an aggregate's column.
pub(in crate::spl) open spec fn ask_column(cols: Layout, a: Asked) -> Column {
    if a.function is Values || a.function is List {
        Column { kind: Kind::Text, list: true, evaluated: false }
    } else if is_timed(cols, a) {
        Column { kind: Kind::Time, list: false, evaluated: false }
    } else if by_time(a.function) || by_turn(a.function) {
        end_column(cols, a)
    } else {
        Column { kind: Kind::Num, list: false, evaluated: false }
    }
}

/// Whether an aggregate gives a time: the least or the greatest one.
pub(in crate::spl) open spec fn is_timed(cols: Layout, a: Asked) -> bool {
    (a.function is Least || a.function is Greatest) && known_read(cols, a.of).kind is Time
}

/// What is known of the columns after.
pub(in crate::spl) open spec fn grouped_cols(
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    after: Layout,
) -> bool {
    &&& after.closed && !after.arrival && after.elements == cols.elements
    &&& after.clock == if after.known.contains_key("_time"@) {
        Clock::Column
    } else {
        Clock::Gone
    }
    &&& after.known.dom() == by.to_set().union(names_of(asks).to_set())
    &&& forall|i: int|
        0 <= i < by.len() ==> after.known[#[trigger] by[i]] == key_column(known_of(cols, by[i]))
    &&& forall|j: int|
        0 <= j < asks.len() ==> after.known[(#[trigger] asks[j]).name] == ask_column(cols, asks[j])
}

/// What is known of the columns after where a key that is a time stays one.
pub(in crate::spl) open spec fn clocked_cols(
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    after: Layout,
) -> bool {
    &&& after.closed && !after.arrival && after.elements == cols.elements
    &&& after.clock == if after.known.contains_key("_time"@) {
        Clock::Column
    } else {
        Clock::Gone
    }
    &&& after.known.dom() == by.to_set().union(names_of(asks).to_set())
    &&& forall|i: int|
        0 <= i < by.len() ==> after.known[#[trigger] by[i]] == clock_column(known_of(cols, by[i]))
    &&& forall|j: int|
        0 <= j < asks.len() ==> after.known[(#[trigger] asks[j]).name] == ask_column(cols, asks[j])
}

// ---- What the aggregates say
/// The most values that a list may have for `mvcount` to count them.
pub(in crate::spl) open spec fn most_values() -> int {
    0x7fff_ffff_ffff_ffff
}

/// Whether a value is as a column of an aggregate holds it.
pub(in crate::spl) open spec fn well(cols: Layout, a: Asked, v: Value, most: nat) -> bool {
    if a.function is Values {
        some_texts(v, most)
    } else if a.function is List {
        list_well(v)
    } else if counts_always(a.function) {
        v is Int
    } else if is_timed(cols, a) {
        v is Missing || is_time(v)
    } else if by_time(a.function) || by_turn(a.function) {
        end_well(known_read(cols, a.of).kind, v)
    } else {
        v is Missing || v is Int || v is Real
    }
}

/// How many texts an aggregate finds in some rows.
pub(in crate::spl) open spec fn texts_found(
    s: Searched,
    cols: Layout,
    rows: Seq<Record>,
    of: Of,
) -> Set<Text> {
    texts_in(held_in(s, cols, rows, of)).to_set()
}

/// The rows of some numbers.
pub(in crate::spl) open spec fn rows_at(table: Tuples, members: Seq<int>) -> Seq<Record> {
    members.map_values(|i: int| table[i].row)
}

/// What is said of each aggregate of the node: it is what Splunk's gives of the same rows, where
/// it is ready for them. Of one that goes by the order of the table it is only what it may hold.
pub(in crate::spl) open spec fn asks_told(s: Searched, cols: Layout, asks: Seq<Asked>) -> Told {
    |k: int, table: Tuples, members: Seq<int>, v: Value|
        {
            let rows = rows_at(table, members);
            &&& !by_order(asks[k].function) && is_ready(asks[k], held_in(s, cols, rows, asks[k].of))
                ==> gives_of(s, cols, rows, false, asks[k], one(v))
            &&& well(cols, asks[k], v, texts_found(s, cols, rows, asks[k].of).len())
            &&& asks[k].function is Greatest ==> {
                let held = held_in(s, cols, rows, asks[k].of);
                held.len() > 0 ==> held.contains(v)
            }
        }
}

/// Whether an aggregate of the module is what is asked, on rows of which `good` holds.
/// `value` is what its term gives.
pub(in crate::spl) open spec fn asks_so(
    w: World,
    s: Searched,
    cols: Layout,
    ask: Asked,
    a: means::Aggregate,
    at: Scope,
    good: spec_fn(Record) -> bool,
    value: spec_fn(Record) -> Value,
) -> bool {
    &&& is_told(cols, ask)
    &&& a.estimate is None && (a.condition is None || ask.of is Says)
    &&& if ask.of is Rows {
        a.of is None && a.agg is Count && a.order is None
    } else if let Of::Says(e) = ask.of {
        &&& a.of is None && a.agg is Count && a.order is None
        &&& a.condition matches Some(c) && forall|there: Scope|
            #![trigger within(there, at)]
            within(there, at) && good(there.row) ==> crate::told::tells(
                w,
                c,
                there,
                holds_of(s, cols, e)(there.row),
            )
    } else {
        &&& is_raw(ask.function) || by_time(ask.function) || a.each
        &&& a.of matches Some(x) && forall|there: Scope|
            #![trigger within(there, at)]
            within(there, at) && good(there.row) ==> gives(w, x, there, value(there.row))
        &&& match ask.function {
            Function::Count => a.agg is Count && a.order is None && reads_items(
                s,
                cols,
                ask,
                a.each,
                good,
                value,
            ),
            Function::Sum => a.agg is Sum && a.order is None && a.empty == Some(Value::Missing)
                && reads_amounts(s, cols, ask, a.each, good, value),
            Function::Mean => a.agg is Avg && a.order is None && a.empty == Some(Value::Missing)
                && reads_amounts(s, cols, ask, a.each, good, value),
            Function::Least => a.agg is Min && a.order is None && a.empty == Some(Value::Missing)
                && reads_items(s, cols, ask, a.each, good, value),
            Function::Greatest => a.agg is Max && a.order is None && a.empty == Some(Value::Missing)
                && reads_items(s, cols, ask, a.each, good, value),
            Function::Deviation(_) | Function::Variance(_) => as_spread(ask.function, a)
                && a.order is None && reads_amounts(s, cols, ask, a.each, good, value),
            Function::Earliest | Function::Latest => as_ended(cols, ask.function, a) && reads_ends(
                s,
                cols,
                ask,
                good,
                value,
            ),
            Function::Distinct => a.agg is Distinct && a.order is None && forall|row: Record|
             #[trigger]
                good(row) ==> textual(read_of(s, cols, row, ask.of), value(row)),
            _ => a.agg is Distincts && by_value(w, a) && a.max is None && a.empty == Some(
                Value::Missing,
            ) && forall|row: Record| #[trigger]
                good(row) ==> textual(read_of(s, cols, row, ask.of), value(row)),
        }
    }
}

/// Whether an aggregate may read a value: `min` and `max` what the column is known to hold.
pub(in crate::spl) open spec fn may_read_one(cols: Layout, ask: Asked, x: Value) -> bool {
    match ask.function {
        Function::Least | Function::Greatest => if is_timed(cols, ask) {
            is_time(x)
        } else {
            x is Int || x is Real
        },
        _ => true,
    }
}

/// Whether it may read some.
pub(in crate::spl) open spec fn may_read(cols: Layout, ask: Asked, items: Seq<Value>) -> bool {
    forall|i: int| 0 <= i < items.len() ==> may_read_one(cols, ask, #[trigger] items[i])
}

/// Whether what an aggregate reads of a row is what Splunk's does.
pub(in crate::spl) open spec fn reads_items(
    s: Searched,
    cols: Layout,
    ask: Asked,
    each: bool,
    good: spec_fn(Record) -> bool,
    value: spec_fn(Record) -> Value,
) -> bool {
    forall|row: Record| #[trigger]
        good(row) ==> {
            let items = values_of(read_of(s, cols, row, ask.of));
            &&& opentide_semantics::function::present(pieces(each, value(row))) == items
            &&& may_read(cols, ask, items)
        }
}

/// Whether the numbers that an aggregate reads of a row are those that Splunk's does, each as the
/// module reads it.
pub(in crate::spl) open spec fn reads_amounts(
    s: Searched,
    cols: Layout,
    ask: Asked,
    each: bool,
    good: spec_fn(Record) -> bool,
    value: spec_fn(Record) -> Value,
) -> bool {
    forall|row: Record| #[trigger]
        good(row) ==> {
            let read = opentide_semantics::function::present(pieces(each, value(row)));
            &&& are_bare(read)
            &&& are_unclocked(read)
            &&& numbers_in(read, false) == numbers_in(
                values_of(read_of(s, cols, row, ask.of)),
                false,
            )
            &&& read.len() == values_of(read_of(s, cols, row, ask.of)).len()
        }
}

/// The same of a percentile, which leaves out what has a blank beside it.
pub(in crate::spl) open spec fn reads_shares(
    s: Searched,
    cols: Layout,
    ask: Asked,
    each: bool,
    good: spec_fn(Record) -> bool,
    value: spec_fn(Record) -> Value,
) -> bool {
    forall|row: Record| #[trigger]
        good(row) ==> {
            let read = opentide_semantics::function::present(pieces(each, value(row)));
            let items = values_of(read_of(s, cols, row, ask.of));
            &&& are_bare(read)
            &&& are_unclocked(read)
            &&& read.len() <= items.len()
            &&& small_numbers(items) ==> numbers_in(read, false) == numbers_in(
                items.filter(unblanked()),
                false,
            )
        }
}

/// What is there of two lists.
pub(in crate::spl) proof fn lemma_present_add(a: Seq<Value>, b: Seq<Value>)
    ensures
        opentide_semantics::function::present(a + b) == opentide_semantics::function::present(a)
            + opentide_semantics::function::present(b),
{
    let there = |v: Value| !(v is Missing);
    Seq::filter_distributes_over_add(a, b, there);
    super::cells::lemma_same_filter(a + b, there, |v: Value| !(v is Missing));
    super::cells::lemma_same_filter(a, there, |v: Value| !(v is Missing));
    super::cells::lemma_same_filter(b, there, |v: Value| !(v is Missing));
}

/// The texts of two lists.
pub(in crate::spl) proof fn lemma_texts_add(a: Seq<Value>, b: Seq<Value>)
    ensures
        texts_in(a + b) == texts_in(a) + texts_in(b),
{
    let has = |x: Value| super::meaning::terms::text_of(x) is Some;
    let of = |x: Value| super::meaning::terms::text_of(x)->0;
    Seq::filter_distributes_over_add(a, b, has);
    assert((a.filter(has) + b.filter(has)).map_values(of) =~= a.filter(has).map_values(of)
        + b.filter(has).map_values(of));
    super::cells::lemma_same_filter(
        a + b,
        has,
        |x: Value| super::meaning::terms::text_of(x) is Some,
    );
}

/// The values of the rows, one row after another: they are Splunk's, and each is one that the
/// aggregate may read.
proof fn lemma_read_items(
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
        reads_items(s, cols, ask, each, good, value),
    ensures
        opentide_semantics::function::present(read_by(table, members, each, value)) == held_in(
            s,
            cols,
            rows_at(table, members),
            ask.of,
        ),
        may_read(cols, ask, held_in(s, cols, rows_at(table, members), ask.of)),
    decreases members.len(),
{
    if members.len() > 0 {
        let front = members.drop_last();
        assert(all_in(table, front, good)) by {
            assert forall|k: int| 0 <= k < front.len() implies 0 <= #[trigger] front[k]
                < table.len() by {
                assert(front[k] == members[k]);
            }
        }
        lemma_read_items(s, cols, ask, each, table, front, good, value);
        let rows = rows_at(table, members);
        assert(rows.drop_last() =~= rows_at(table, front));
        let row = table[members.last()].row;
        assert(rows.last() == row);
        assert(0 <= members[members.len() - 1] < table.len());
        assert(good(row));
        lemma_present_add(read_by(table, front, each, value), pieces(each, value(row)));
        let (a, b) = (
            held_in(s, cols, rows_at(table, front), ask.of),
            values_of(read_of(s, cols, row, ask.of)),
        );
        assert forall|i: int| 0 <= i < (a + b).len() implies may_read_one(
            cols,
            ask,
            #[trigger] (a + b)[i],
        ) by {
            if i < a.len() {
                assert((a + b)[i] == a[i]);
            } else {
                assert((a + b)[i] == b[i - a.len()]);
            }
        }
    } else {
        reveal(Seq::filter);
        assert(rows_at(table, members) =~= Seq::empty());
    }
}

/// The numbers of the rows, one row after another.
pub(in crate::spl) proof fn lemma_read_amounts(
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
        reads_amounts(s, cols, ask, each, good, value),
    ensures
        ({
            let read = opentide_semantics::function::present(read_by(table, members, each, value));
            &&& are_bare(read)
            &&& are_unclocked(read)
            &&& numbers_in(read, false) == numbers_in(
                held_in(s, cols, rows_at(table, members), ask.of),
                false,
            )
            &&& read.len() == held_in(s, cols, rows_at(table, members), ask.of).len()
        }),
    decreases members.len(),
{
    hide(super::counted_sums::is_bare);
    hide(opentide_semantics::number::clocked);
    if members.len() > 0 {
        let front = members.drop_last();
        assert(all_in(table, front, good)) by {
            assert forall|k: int| 0 <= k < front.len() implies 0 <= #[trigger] front[k]
                < table.len() by {
                assert(front[k] == members[k]);
            }
        }
        lemma_read_amounts(s, cols, ask, each, table, front, good, value);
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
        assert forall|i: int| 0 <= i < (a + b).len() implies super::counted_sums::is_bare(
            #[trigger] (a + b)[i],
        ) && !opentide_semantics::number::clocked(one((a + b)[i])) by {
            if i < a.len() {
                assert((a + b)[i] == a[i]);
            } else {
                assert((a + b)[i] == b[i - a.len()]);
            }
        }
        lemma_numbers_add(a, b);
        lemma_numbers_add(
            held_in(s, cols, rows_at(table, front), ask.of),
            values_of(read_of(s, cols, row, ask.of)),
        );
    } else {
        reveal(Seq::filter);
        assert(rows_at(table, members) =~= Seq::empty());
    }
}

/// The values of the rows, one row after another: they are the texts of Splunk's.
proof fn lemma_read_texts(
    s: Searched,
    cols: Layout,
    of: Of,
    table: Tuples,
    members: Seq<int>,
    good: spec_fn(Record) -> bool,
    value: spec_fn(Record) -> Value,
)
    requires
        all_in(table, members, good),
        forall|row: Record| #[trigger] good(row) ==> textual(read_of(s, cols, row, of), value(row)),
    ensures
        opentide_semantics::function::present(read_by(table, members, true, value)) == texts_in(
            held_in(s, cols, rows_at(table, members), of),
        ).map_values(a_text()),
    decreases members.len(),
{
    if members.len() > 0 {
        let front = members.drop_last();
        assert(all_in(table, front, good)) by {
            assert forall|k: int| 0 <= k < front.len() implies 0 <= #[trigger] front[k]
                < table.len() by {
                assert(front[k] == members[k]);
            }
        }
        lemma_read_texts(s, cols, of, table, front, good, value);
        let rows = rows_at(table, members);
        assert(rows.drop_last() =~= rows_at(table, front));
        let row = table[members.last()].row;
        assert(rows.last() == row);
        assert(0 <= members[members.len() - 1] < table.len());
        assert(good(row));
        lemma_present_add(read_by(table, front, true, value), pieces(true, value(row)));
        let (a, b) = (
            held_in(s, cols, rows_at(table, front), of),
            values_of(read_of(s, cols, row, of)),
        );
        lemma_texts_add(a, b);
        assert((texts_in(a) + texts_in(b)).map_values(a_text()) =~= texts_in(a).map_values(a_text())
            + texts_in(b).map_values(a_text()));
    } else {
        reveal(Seq::filter);
        assert(rows_at(table, members) =~= Seq::empty());
        assert(texts_in(Seq::empty()).map_values(a_text()) =~= Seq::empty());
    }
}

/// An aggregate of the module says what Splunk's gives.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_ask_told(
    w: World,
    s: Searched,
    cols: Layout,
    asks: Seq<Asked>,
    k: int,
    a: means::Aggregate,
    at: Scope,
    good: spec_fn(Record) -> bool,
    value: spec_fn(Record) -> Value,
    table: Tuples,
    members: Seq<int>,
    turn: opentide_semantics::env::Site,
    here: Scope,
)
    requires
        asks_so(w, s, cols, asks[k], a, at, good, value),
        within(here, at),
        all_in(table, members, good),
    ensures
        opentide_semantics::aggregate::aggregate(
            w.env,
            meant_agg(w, a),
            table,
            members,
            turn,
            here,
        ) matches Ok(v) && asks_told(s, cols, asks)(k, table, members, v),
{
    hide(gives_of);
    hide(held_in);
    hide(all_in);
    let ask = asks[k];
    let read = if ask.of is Rows {
        None
    } else {
        Some(value)
    };
    assert forall|there: Scope| #[trigger] within(there, here) implies within(there, at) by {}
    if let Of::Says(e) = ask.of {
        lemma_tested_told(w, s, cols, ask, e, a, table, members, turn, here, good);
        return;
    }
    if by_time(ask.function) {
        lemma_ended_told(w, s, cols, ask, a, table, members, turn, here, good, value);
        reveal(gives_of);
        return;
    }
    lemma_aggregate_of(w, a, table, members, turn, here, read, None, good);
    let v = opentide_semantics::aggregate::aggregate(
        w.env,
        meant_agg(w, a),
        table,
        members,
        turn,
        here,
    )->Ok_0;
    let rows = rows_at(table, members);
    let items = read_by(table, members, a.each, value);
    let held = held_in(s, cols, rows, ask.of);
    match ask.function {
        Function::Count => {
            if !(ask.of is Rows) {
                lemma_read_items(s, cols, ask, a.each, table, members, good, value);
                lemma_counted(w.env, a, items, v);
            }
            assert(gives_of(s, cols, rows, false, ask, one(v))) by {
                reveal(gives_of);
            }
        },
        Function::Sum => {
            lemma_read_amounts(s, cols, ask, a.each, table, members, good, value);
            lemma_summed(w.env, a, items, v);
            assert(is_ready(ask, held) ==> gives_of(s, cols, rows, false, ask, one(v))) by {
                reveal(gives_of);
            }
        },
        Function::Mean => {
            lemma_read_amounts(s, cols, ask, a.each, table, members, good, value);
            lemma_averaged(w.env, a, items, v);
            assert(is_ready(ask, held) ==> gives_of(s, cols, rows, false, ask, one(v))) by {
                reveal(gives_of);
            }
        },
        Function::Deviation(_) | Function::Variance(_) => {
            lemma_read_amounts(s, cols, ask, a.each, table, members, good, value);
            lemma_spread(w.env, a, ask.function, items, v);
            assert(is_ready(ask, held) ==> gives_of(s, cols, rows, false, ask, one(v))) by {
                reveal(gives_of);
            }
        },
        Function::Least => {
            lemma_read_items(s, cols, ask, a.each, table, members, good, value);
            lemma_outermost(w.env, a, items, false, v);
            assert(is_ready(ask, held) ==> gives_of(s, cols, rows, false, ask, one(v))) by {
                reveal(gives_of);
            }
        },
        Function::Greatest => {
            lemma_read_items(s, cols, ask, a.each, table, members, good, value);
            lemma_outermost(w.env, a, items, true, v);
            assert(is_ready(ask, held) ==> gives_of(s, cols, rows, false, ask, one(v))) by {
                reveal(gives_of);
            }
        },
        Function::Distinct => {
            lemma_read_texts(s, cols, ask.of, table, members, good, value);
            lemma_distinct(w.env, a, items, texts_in(held), v);
            assert(gives_of(s, cols, rows, false, ask, one(v))) by {
                reveal(gives_of);
            }
        },
        _ => {
            lemma_read_texts(s, cols, ask.of, table, members, good, value);
            lemma_set_of(w.env, a, items, held, v);
            assert(gives_of(s, cols, rows, false, ask, one(v))) by {
                reveal(gives_of);
            }
        },
    }
}

// ---- The row of a group
/// A row with some columns set, each name once.
pub(in crate::spl) proof fn lemma_over_cells(r: Record, other: Record)
    requires
        is_plain_row(r),
        forall|i: int, j: int|
            0 <= i < j < other.len() ==> (#[trigger] other[i]).0 != (#[trigger] other[j]).0,
        forall|i: int| 0 <= i < other.len() ==> is_flat(one((#[trigger] other[i]).1)),
    ensures
        is_plain_row(over(r, other)),
        forall|i: int|
            0 <= i < other.len() ==> cell(over(r, other), (#[trigger] other[i]).0) == other[i].1,
        forall|n: Text|
            (forall|i: int| 0 <= i < other.len() ==> (#[trigger] other[i]).0 != n)
                ==> #[trigger] cell(over(r, other), n) == cell(r, n),
    decreases other.len(),
{
    if other.len() > 0 {
        let front = other.drop_last();
        let last = other.last();
        assert(last == other[other.len() - 1]);
        assert forall|i: int| 0 <= i < front.len() implies #[trigger] front[i] == other[i] by {}
        lemma_over_cells(r, front);
        lemma_written(over(r, front), last.0, last.1);
        assert forall|i: int| 0 <= i < other.len() implies cell(
            over(r, other),
            (#[trigger] other[i]).0,
        ) == other[i].1 by {
            if i < front.len() {
                assert(front[i] == other[i]);
                assert(other[i].0 != other[other.len() - 1].0);
            }
        }
        assert forall|n: Text|
            (forall|i: int|
                0 <= i < other.len() ==> (#[trigger] other[i]).0 != n) implies #[trigger] cell(
            over(r, other),
            n,
        ) == cell(r, n) by {
            assert(other[other.len() - 1].0 != n);
            assert forall|i: int| 0 <= i < front.len() implies (#[trigger] front[i]).0 != n by {
                assert(front[i] == other[i]);
            }
        }
    }
}

/// Whether a row is that of a group: its key's texts, what each aggregate gives, and nothing
/// else.
pub(in crate::spl) open spec fn is_out(
    row: Record,
    by: Seq<Text>,
    asks: Seq<Asked>,
    k: Seq<Text>,
    said: Seq<Value>,
) -> bool {
    &&& is_plain_row(row)
    &&& forall|i: int|
        0 <= i < by.len() ==> cell(row, column_of(#[trigger] by[i])) == Value::Str(k[i])
    &&& forall|j: int|
        0 <= j < asks.len() ==> cell(row, column_of((#[trigger] asks[j]).name)) == said[j]
    &&& forall|n: Text|
        (forall|i: int| 0 <= i < by.len() ==> column_of(#[trigger] by[i]) != n) && (forall|j: int|
            0 <= j < asks.len() ==> column_of((#[trigger] asks[j]).name) != n) ==> #[trigger] cell(
            row,
            n,
        ) is Missing
}

/// The names of the columns that some fields have.
pub(in crate::spl) open spec fn columns_of(names: Seq<Text>) -> Seq<Text> {
    names.map_values(|name: Text| column_of(name))
}

/// The texts of a key.
pub(in crate::spl) open spec fn key_texts(k: Seq<Value>) -> Seq<Text> {
    k.map_values(|v: Value| v->Str_0)
}

/// Texts are the keys that they are.
pub(in crate::spl) proof fn lemma_key_texts(k: Seq<Value>, n: nat)
    requires
        is_texts(n)(k),
    ensures
        as_keys(k) == key_texts(k).map_values(|t: Text| Key::Str(t)),
        key_texts(k).len() == n,
{
    assert forall|i: int| 0 <= i < k.len() implies #[trigger] as_keys(k)[i] == Key::Str(
        key_texts(k)[i],
    ) by {
        assert(k[i] is Str);
    }
    assert(as_keys(k) =~= key_texts(k).map_values(|t: Text| Key::Str(t)));
}

/// The texts of one key are the key.
pub(in crate::spl) proof fn lemma_same_texts(a: Seq<Text>, b: Seq<Text>)
    requires
        a.map_values(|t: Text| Key::Str(t)) == b.map_values(|t: Text| Key::Str(t)),
    ensures
        a == b,
{
    let (x, y) = (a.map_values(|t: Text| Key::Str(t)), b.map_values(|t: Text| Key::Str(t)));
    assert(a.len() == x.len() && b.len() == y.len());
    assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
        assert(x[i] == Key::Str(a[i]) && y[i] == Key::Str(b[i]));
    }
    assert(a =~= b);
}

/// What an aggregate gives is no list in a list.
pub(in crate::spl) proof fn lemma_well_flat(cols: Layout, a: Asked, v: Value, most: nat)
    requires
        well(cols, a, v, most),
    ensures
        is_flat(one(v)),
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            reveal_with_fuel(one, 2);
            assert(a.function is List ==> is_single(items[0]));
            assert(!(a.function is List) ==> items[0] is Str);
        } else {
            assert forall|i: int| 0 <= i < listed(one(v)).len() implies ({
                let x = #[trigger] listed(one(v))[i];
                !(x is List) && !(x is Map) && (x is Missing ==> one(v) is Missing)
            }) by {
                assert(a.function is List ==> is_single(items[i]));
                assert(!(a.function is List) ==> items[i] is Str);
            }
        }
    }
}

/// The row that the node gives of a group.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_group_cells(
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    k: Seq<Value>,
    said: Seq<Value>,
    most: spec_fn(int) -> nat,
)
    requires
        keyed_groups(cols, by, asks),
        is_texts(by.len())(k),
        said.len() == asks.len(),
        forall|j: int| 0 <= j < asks.len() ==> well(cols, asks[j], #[trigger] said[j], most(j)),
    ensures
        is_out(
            over(
                over(Seq::empty(), key_columns(columns_of(by), k)),
                Seq::new(asks.len(), |j: int| (column_of(asks[j].name), said[j])),
            ),
            by,
            asks,
            key_texts(k),
            said,
        ),
{
    let first = key_columns(columns_of(by), k);
    let more = Seq::new(asks.len(), |j: int| (column_of(asks[j].name), said[j]));
    let none = Seq::<(Text, Value)>::empty();
    assert(is_plain_row(none)) by {
        assert(as_map(none) =~= Map::empty());
    }
    assert forall|n: Text| #[trigger] cell(none, n) is Missing by {
        assert(as_map(none) =~= Map::empty());
    }
    assert forall|i: int| 0 <= i < first.len() implies (#[trigger] first[i]).0 == column_of(by[i])
        && first[i].1 == Value::Str(key_texts(k)[i]) && is_flat(one(first[i].1)) by {
        assert(k[i] is Str);
        assert(with_ints(k[i]) == k[i]);
    }
    assert forall|i: int, j: int| 0 <= i < j < first.len() implies (#[trigger] first[i]).0 != (
    #[trigger] first[j]).0 by {
        lemma_column_of(by[i], by[j]);
        assert(by[i] != by[j]);
    }
    lemma_over_cells(none, first);
    let mid = over(none, first);
    assert forall|j: int| 0 <= j < more.len() implies is_flat(one((#[trigger] more[j]).1)) by {
        assert(well(cols, asks[j], said[j], most(j)));
        lemma_well_flat(cols, asks[j], said[j], most(j));
    }
    assert forall|i: int, j: int| 0 <= i < j < more.len() implies (#[trigger] more[i]).0 != (
    #[trigger] more[j]).0 by {
        lemma_column_of(asks[i].name, asks[j].name);
        assert(names_of(asks)[i] == asks[i].name && names_of(asks)[j] == asks[j].name);
    }
    lemma_over_cells(mid, more);
    let row = over(mid, more);
    assert forall|i: int| 0 <= i < by.len() implies cell(row, column_of(#[trigger] by[i]))
        == Value::Str(key_texts(k)[i]) by {
        assert forall|j: int| 0 <= j < more.len() implies (#[trigger] more[j]).0 != column_of(
            by[i],
        ) by {
            lemma_column_of(asks[j].name, by[i]);
            assert(!by.contains(asks[j].name));
        }
        assert(cell(row, column_of(by[i])) == cell(mid, column_of(by[i])));
        assert(first[i].0 == column_of(by[i]));
    }
    assert forall|j: int| 0 <= j < asks.len() implies cell(
        row,
        column_of((#[trigger] asks[j]).name),
    ) == said[j] by {
        assert(more[j].0 == column_of(asks[j].name));
    }
    assert forall|n: Text|
        (forall|i: int| 0 <= i < by.len() ==> column_of(#[trigger] by[i]) != n) && (forall|j: int|
            0 <= j < asks.len() ==> column_of((#[trigger] asks[j]).name)
                != n) implies #[trigger] cell(row, n) is Missing by {
        assert forall|j: int| 0 <= j < more.len() implies (#[trigger] more[j]).0 != n by {
            assert(column_of(asks[j].name) != n);
        }
        assert forall|i: int| 0 <= i < first.len() implies (#[trigger] first[i]).0 != n by {
            assert(column_of(by[i]) != n);
        }
        assert(cell(row, n) == cell(mid, n));
        assert(cell(mid, n) == cell(none, n));
    }
}

/// A field after stands in its own column.
pub(in crate::spl) proof fn lemma_after_place(
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    after: Layout,
    n: Text,
)
    requires
        grouped_cols(cols, by, asks, after),
    ensures
        place_of(after, n) == column_of(n),
{
}

/// The row of a group is one that an expression may be asked of.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_out_row(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    after: Layout,
    row: Record,
    k: Seq<Text>,
    said: Seq<Value>,
    most: spec_fn(int) -> nat,
)
    requires
        keyed_groups(cols, by, asks),
        grouped_cols(cols, by, asks, after),
        cols.elements == Map::<Text, Text>::empty(),
        is_out(row, by, asks, k, said),
        said.len() == asks.len(),
        forall|j: int|
            0 <= j < asks.len() ==> well(cols, asks[j], #[trigger] said[j], most(j)) && most(j)
                <= most_values(),
    ensures
        is_row(g, of, after, row),
{
    let on = on_row(asks_of(g, of), after, row);
    let text = Column { kind: Kind::Text, list: true, evaluated: false };
    lemma_time_names();
    assert forall|name: Text| true implies ({
        let v = #[trigger] super::meaning::read(on, column_of(name));
        &&& after.known.contains_key(name) ==> super::meaning::can_hold(after.known[name], v)
        &&& !after.known.contains_key(name) ==> v is Missing
        &&& super::expression::as_splunk_holds(v)
    }) by {
        lemma_reads_itself(row, column_of(name));
        lemma_known_cell(cols, by, asks, after, row, k, said, name, most);
    }
    assert forall|at: Text| is_flat(#[trigger] super::meaning::read(on, at)) by {
        lemma_reads_itself(row, at);
    }
    assert(laid_out(on)) by {
        assert forall|name: Text| !after.known.contains_key(name) implies super::meaning::can_hold(
            text,
            #[trigger] super::meaning::read(on, column_of(name)),
        ) by {}
    }
    assert(super::expression::fields_as_splunk(on)) by {
        assert forall|name: Seq<char>|
            super::expression::as_splunk_holds(#[trigger] super::meaning::field(on, name)) by {
            lemma_after_place(cols, by, asks, after, name);
            assert(super::meaning::field(on, name) == super::meaning::read(on, column_of(name)));
        }
    }
}

/// What stands in the column of a field.
pub(in crate::spl) proof fn lemma_known_cell(
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    after: Layout,
    row: Record,
    k: Seq<Text>,
    said: Seq<Value>,
    name: Text,
    most: spec_fn(int) -> nat,
)
    requires
        keyed_groups(cols, by, asks),
        grouped_cols(cols, by, asks, after),
        is_out(row, by, asks, k, said),
        said.len() == asks.len(),
        forall|j: int|
            0 <= j < asks.len() ==> well(cols, asks[j], #[trigger] said[j], most(j)) && most(j)
                <= most_values(),
    ensures
        ({
            let v = one(cell(row, column_of(name)));
            &&& after.known.contains_key(name) ==> super::meaning::can_hold(after.known[name], v)
            &&& !after.known.contains_key(name) ==> v is Missing
            &&& super::expression::as_splunk_holds(v)
        }),
{
    let v = cell(row, column_of(name));
    if by.contains(name) {
        let i = choose|i: int| 0 <= i < by.len() && by[i] == name;
        assert(v == Value::Str(k[i]));
        assert(after.known[by[i]] == key_column(known_of(cols, by[i])));
        assert(listed(one(v)) =~= seq![v]);
        assert(by.to_set().contains(name));
    } else if names_of(asks).contains(name) {
        let j = choose|j: int| 0 <= j < asks.len() && names_of(asks)[j] == name;
        assert(asks[j].name == name);
        assert(v == said[j]);
        assert(well(cols, asks[j], said[j], most(j)));
        assert(after.known[asks[j].name] == ask_column(cols, asks[j]));
        assert(names_of(asks).to_set().contains(name));
        if let Value::List(items) = v {
            if items.len() == 1 {
                reveal_with_fuel(one, 2);
                assert(asks[j].function is List ==> is_single(items[0]));
                assert(!(asks[j].function is List) ==> items[0] is Str);
                assert(listed(one(v)) =~= seq![items[0]]);
            } else {
                assert(one(v) == v);
                assert(asks[j].function is List ==> forall|i: int|
                    0 <= i < items.len() ==> is_single(#[trigger] items[i]));
            }
        } else {
            assert(listed(one(v)) =~= seq![v]);
        }
    } else {
        assert(!after.known.contains_key(name));
        assert forall|i: int| 0 <= i < by.len() implies column_of(#[trigger] by[i]) != column_of(
            name,
        ) by {
            lemma_column_of(by[i], name);
        }
        assert forall|j: int| 0 <= j < asks.len() implies column_of((#[trigger] asks[j]).name)
            != column_of(name) by {
            lemma_column_of(asks[j].name, name);
            assert(names_of(asks)[j] == asks[j].name);
        }
        assert(v is Missing);
    }
}

} // verus!
