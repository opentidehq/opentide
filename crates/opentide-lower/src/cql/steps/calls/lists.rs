//! A list of functions, `[min(a), max(b)]`, as a stage: a `group` of all rows with an
//! aggregate for each function, and one row of no event too, as the page of `stats()`
//! says. It is proved for two functions at least, each `count()`, `min()`, `max()` or `avg()` under a
//! name of its own, also as `stats([…])`. What the row of such a list is, is
//! `flow::folds_list`. A list with a count in it also counts all rows, so that a count of no
//! events can be taken out of the row (`flow::folds_noughts`).
//!
//! Every other list goes to `stats_entry`, which is not proved yet.
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::members::says_in;
use opentide_core::ByteSpan;
use opentide_cql::reading::{Arg, Assignment, Call, Given, Kind};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Agg, Aggregate, Constant, Keys, Op, Plan, Term, int};
#[cfg(verus_keep_ghost)]
use crate::made::Reads as _;
use crate::placed;
#[cfg(verus_keep_ghost)]
use crate::told::plans::has_all;
use crate::words::OnEmpty;
#[cfg(verus_keep_ghost)]
use crate::{
    made::says_term,
    told::{second, worth},
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, holds, one, value_at};

#[cfg(verus_keep_ghost)]
use super::super::super::flow;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::Stage;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::groups::text_said;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::all_alike;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::bridge::lemma_worth_there;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::drops::lemma_weaker;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds::{Said, grouped_row, lemma_group_folds, on_none};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_collect::{put_together, says_texts};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_count::says_all;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_distinct::{lemma_says_distinct, says_distinct};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_list::{
    Worth, all_read_as, columns_named, headed, is_cut, lemma_cut_of, lemma_in_list_row,
    lemma_list_columns, lemma_list_flows, lemma_list_layout, lemma_more_run, lemma_no_run,
    lemma_read_names, lemma_run, own_names, read_in, reads_as_column, reads_as_columns,
    reads_as_latest, said_by, shown_all, stands, typed,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_noughts::{
    lemma_counted_list_flows, lemma_shown_of_none, nought_of, noughted, takes_noughts,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_sum::says_summed;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::layouts::sets_in;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sets::lemma_as_flows;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sort_terms::{lemma_picks_word, picks};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Layout, args_of, argument, column_of, is_array, items_of};
use super::super::super::names::bare;
#[cfg(verus_keep_ghost)]
use super::super::super::names::texts_of;
#[cfg(verus_keep_ghost)]
use super::super::super::read::{known_number, lemma_known_number};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::aggregates;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::in_any_order;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::aggregates::field_in;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::aggregates::{OneField, one_field_read};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::aggregates::{
    Reading, alone, called_reading, columns_of, function_read, gathered, item_reading,
    list_reading, one_field_of, stats_of, unparened,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::aggregates::{
    as_function, collect_read, count_reading, functions_of,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::aggregates::{fields_in, only, select_last_read, texts};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::calls::{aggregate_means, is_box, stats_means};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::{name_in, of_parameters, once_each, rows_asked};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Asked, Events};
use super::super::super::{Columns, DEPTH, Flow, Lowerer};
#[cfg(verus_keep_ghost)]
use super::super::chain::staged;
use super::super::folds::count_written;
#[cfg(verus_keep_ghost)]
use super::super::folds::lemma_select_last_called;
#[cfg(verus_keep_ghost)]
use super::super::folds::written_of;
use super::super::folds::{count_asked, extreme_asked, grouped_columns, mean_asked};
#[cfg(verus_keep_ghost)]
use super::super::folds::{number_kind, number_name};
use super::super::written::{
    each_once, field_written, given, items_in, names_written, text_written,
};
use super::collects::{collected_at, one_collected};
use super::latest::events_by_time;
#[cfg(verus_keep_ghost)]
use crate::cql::flow::folds_sum::summed_shown;
#[cfg(verus_keep_ghost)]
use crate::cql::lemma_plans_vendors;
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

/// What a function of a list is.
#[verus_verify]
pub(super) enum Function {
    /// `min()` or `max()` of a field: the greatest where the flag holds.
    Furthest(String, bool),
    /// `count()`, of all events or of those with a field; where the flag holds, of the
    /// different values of the field.
    Count(Option<String>, bool),
    /// `avg()` of a field.
    Mean(String),
    /// `selectLast()` of one field, whose column has the field's name.
    Latest(String),
    /// `collect()` of one field, whose column has the field's name, with the separator.
    Collected(String, String),
    /// `sum()` of a field.
    Sum(String),
}

verus! {

/// Whether the `group` writes the column of a function under a scratch name, which a `map`
/// reads.
pub(super) open spec fn scratched(of: Function) -> bool {
    of is Collected || of is Sum
}

} // verus!

/// One function of a list: the column that it writes, and where it is written.
#[verus_verify]
pub(super) struct Column {
    pub(super) name: String,
    pub(super) of: Function,
    pub(super) at: ByteSpan,
}

/// The texts that `collect()` keeps unless told (functions-collect).
#[verus_verify]
pub(crate) const COLLECTED_MOST: u32 = 2000;

verus! {

/// What the column of each function of a list is worth.
pub(super) open spec fn worth_of(column: Column) -> Worth {
    match column.of {
        Function::Furthest(field, greatest) => Worth::Furthest(field@, greatest),
        Function::Count(of, distinct) => Worth::Count(written_of(of), distinct),
        Function::Mean(field) => Worth::Mean(field@),
        Function::Latest(field) => Worth::Latest(field@),
        Function::Collected(field, separator) => Worth::Collected(
            field@,
            COLLECTED_MOST as nat,
            separator@,
        ),
        Function::Sum(field) => Worth::Sum(field@),
    }
}

/// Whether every field whose different values are counted is one whose text the key of the
/// count is: no field that is known to hold a number.
pub(super) open spec fn texts_told(columns: Seq<Column>, cols: Layout) -> bool {
    forall|k: int|
        #![trigger columns[k]]
        0 <= k < columns.len() ==> (columns[k].of matches Function::Count(Some(f), true)
            ==> !known_number(cols, f@)) && (columns[k].of matches Function::Collected(f, _)
            ==> !known_number(cols, f@)) && (columns[k].of matches Function::Sum(f)
            ==> !known_number(cols, f@))
}

/// The column that the `group` writes for a function: its own, but for `collect()`, which
/// has a scratch one.
pub(super) open spec fn grouped_as(column: Column, scratch: Text) -> Text {
    if scratched(column.of) {
        scratch
    } else {
        column.name@
    }
}

/// What the aggregate of the `group` writes there.
pub(super) open spec fn grouped_said(column: Column) -> Said {
    match column.of {
        Function::Collected(field, _) => says_texts(field@, COLLECTED_MOST as nat),
        Function::Sum(field) => says_summed(field@),
        _ => said_by(worth_of(column)),
    }
}

/// Whether the fields that a function names are written.
pub(super) open spec fn named(of: Function) -> bool {
    match of {
        Function::Furthest(field, _) => field@.len() > 0,
        Function::Count(of, distinct) => (of matches Some(field) ==> field@.len() > 0) && (distinct
            ==> of is Some),
        Function::Mean(field) => field@.len() > 0,
        Function::Latest(field) => field@.len() > 0,
        Function::Collected(field, _) => field@.len() > 0,
        Function::Sum(field) => field@.len() > 0,
    }
}

/// Whether an item of a list is read as the function that writes these columns.
pub(super) open spec fn written_as(item: Arg, columns: Seq<Column>) -> bool {
    &&& columns.len() > 0
    &&& forall|k: int|
        0 <= k < columns.len() ==> (#[trigger] columns[k]).name@.len() > 0 && named(columns[k].of)
    &&& forall|cols: Layout, depth: nat|
        depth < DEPTH ==> (#[trigger] item_reading(cols, item, depth) matches Some(reading)
            && reads_as_columns(reading, names_of(columns), worths_of(columns)))
}

pub(super) open spec fn names_of(columns: Seq<Column>) -> Seq<Text> {
    columns.map_values(|one: Column| one.name@)
}

pub(super) open spec fn worths_of(columns: Seq<Column>) -> Seq<Worth> {
    columns.map_values(|one: Column| worth_of(one))
}

/// Whether the items of a list are the functions that write the runs of columns that these
/// places cut.
pub(super) open spec fn written_in(items: Seq<Arg>, columns: Seq<Column>, cuts: Seq<int>) -> bool {
    &&& is_cut(cuts, items.len(), columns.len())
    &&& forall|i: int|
        #![trigger items[i]]
        0 <= i < items.len() ==> written_as(items[i], columns.subrange(cuts[i], cuts[i + 1]))
}

/// Whether the items of a list are the functions that these columns are of.
pub(super) open spec fn all_written(items: Seq<Arg>, columns: Seq<Column>) -> bool {
    &&& own_names(names_of(columns))
    &&& exists|cuts: Seq<int>| #[trigger] written_in(items, columns, cuts)
}

/// The readings of the items of a list.
pub(super) open spec fn readings(cols: Layout, items: Seq<Arg>, depth: nat) -> Seq<Reading> {
    Seq::new(items.len(), |i: int| item_reading(cols, items[i], depth)->0)
}

/// Every column of a list names its fields.
pub(super) proof fn lemma_columns_named(items: Seq<Arg>, columns: Seq<Column>)
    requires
        all_written(items, columns),
    ensures
        forall|k: int|
            0 <= k < columns.len() ==> (#[trigger] columns[k]).name@.len() > 0 && named(
                columns[k].of,
            ),
{
    let cuts = choose|cuts: Seq<int>| #[trigger] written_in(items, columns, cuts);
    assert forall|k: int| 0 <= k < columns.len() implies (#[trigger] columns[k]).name@.len() > 0
        && named(columns[k].of) by {
        let i = lemma_cut_of(cuts, items.len(), columns.len(), k);
        lemma_run(cuts, items.len(), columns.len(), i);
        let some = columns.subrange(cuts[i], cuts[i + 1]);
        assert(written_as(items[i], some));
        assert(some[k - cuts[i]] == columns[k]);
    }
}

/// The readings of the items of a list are those of its columns.
pub(super) proof fn lemma_read_items(
    cols: Layout,
    items: Seq<Arg>,
    depth: nat,
    columns: Seq<Column>,
)
    requires
        depth < DEPTH,
        all_written(items, columns),
    ensures
        forall|i: int|
            #![trigger items[i]]
            0 <= i < items.len() ==> item_reading(cols, items[i], depth) is Some,
        all_read_as(readings(cols, items, depth), names_of(columns), worths_of(columns)),
{
    let of = readings(cols, items, depth);
    let cuts = choose|cuts: Seq<int>| #[trigger] written_in(items, columns, cuts);
    let (names, worths) = (names_of(columns), worths_of(columns));
    assert forall|i: int| #![trigger items[i]] 0 <= i < items.len() implies item_reading(
        cols,
        items[i],
        depth,
    ) is Some by {
        assert(written_as(items[i], columns.subrange(cuts[i], cuts[i + 1])));
    }
    assert forall|i: int| #![trigger of[i]] 0 <= i < of.len() implies reads_as_columns(
        of[i],
        names.subrange(cuts[i], cuts[i + 1]),
        worths.subrange(cuts[i], cuts[i + 1]),
    ) by {
        lemma_run(cuts, items.len(), columns.len(), i);
        let some = columns.subrange(cuts[i], cuts[i + 1]);
        assert(written_as(items[i], some));
        assert(item_reading(cols, items[i], depth) is Some);
        assert(names_of(some) =~= names.subrange(cuts[i], cuts[i + 1]));
        assert(worths_of(some) =~= worths.subrange(cuts[i], cuts[i + 1]));
    }
    assert(read_in(of, names, worths, cuts));
}

/// The column of `selectLast()` has the name of its field.
pub(super) proof fn lemma_latest_names(
    cols: Layout,
    items: Seq<Arg>,
    depth: nat,
    columns: Seq<Column>,
)
    requires
        depth < DEPTH,
        all_written(items, columns),
    ensures
        forall|k: int|
            #![trigger columns[k]]
            0 <= k < columns.len() ==> (columns[k].of matches Function::Latest(f)
                ==> columns[k].name@ == f@) && (columns[k].of matches Function::Collected(f, _)
                ==> columns[k].name@ == f@),
{
    lemma_read_items(cols, items, depth, columns);
    let (names, worths) = (names_of(columns), worths_of(columns));
    lemma_read_names(readings(cols, items, depth), names, worths);
    assert forall|k: int| #![trigger columns[k]] 0 <= k < columns.len() implies (
    columns[k].of matches Function::Latest(f) ==> columns[k].name@ == f@) && (
    columns[k].of matches Function::Collected(f, _) ==> columns[k].name@ == f@) by {
        assert(worths[k] == worth_of(columns[k]));
        assert(names[k] == columns[k].name@);
    }
}

/// A list whose items are all read is read as `stats()` of them.
#[verifier::rlimit(60)]
pub(super) proof fn lemma_read_list(cols: Layout, items: Seq<Arg>, depth: nat)
    requires
        forall|i: int|
            #![trigger items[i]]
            0 <= i < items.len() ==> item_reading(cols, items[i], depth) is Some,
    ensures
        list_reading(cols, items, depth) == Some(stats_of(readings(cols, items, depth))),
{
    hide(called_reading);
    hide(stats_of);
    let of = readings(cols, items, depth);
    // `list_reading` builds its list from a closure of its own, which is this one.
    assert forall|s: Seq<Reading>|
        s.len() == of.len() && (forall|i: int|
            0 <= i < s.len() ==> #[trigger] s[i] == of[i]) implies #[trigger] stats_of(s)
        == stats_of(of) by {
        assert(s =~= of);
    }
    reveal_with_fuel(list_reading, 2);
}

/// `stats([…])` is read as the list that its `function` is.
proof fn lemma_called_stats(cols: Layout, args: Seq<(Text, Arg)>, depth: nat, function: Arg)
    requires
        argument(args, "function"@) == Some(function),
        is_array(function),
        crate::cql::stages::read::columns::of_parameters(args, seq!["function"@]),
        crate::cql::stages::read::columns::once_each(args),
    ensures
        called_reading(cols, "stats"@, args, false, depth) == list_reading(
            cols,
            items_of(function),
            depth,
        ),
{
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
    reveal_with_fuel(called_reading, 2);
    reveal_with_fuel(function_read, 2);
    reveal_with_fuel(unparened, 2);
}

} // verus!

verus! {

/// An `as=` put at the end of arguments that have none is found there, and no other
/// parameter finds anything else.
proof fn lemma_push_named(args: Seq<(Text, Arg)>, v: Arg, n: Text)
    requires
        argument(args, "as"@) is None,
    ensures
        argument(args.push(("as"@, v)), n) == if n == "as"@ {
            Some(v)
        } else {
            argument(args, n)
        },
    decreases args.len(),
{
    let pushed = args.push(("as"@, v));
    if args.len() > 0 {
        assert(pushed.skip(1) =~= args.skip(1).push(("as"@, v)));
        assert(pushed[0] == args[0]);
        lemma_push_named(args.skip(1), v, n);
        reveal_with_fuel(argument, 2);
    } else {
        assert(pushed.skip(1).len() == 0);
        assert(pushed[0] == ("as"@, v));
        reveal_with_fuel(argument, 3);
    }
}

/// And none of the arguments before it is of `as`.
proof fn lemma_none_named(args: Seq<(Text, Arg)>, i: int)
    requires
        argument(args, "as"@) is None,
        0 <= i < args.len(),
    ensures
        args[i].0 != "as"@,
    decreases args.len(),
{
    if i > 0 {
        assert(args.skip(1)[i - 1] == args[i]);
        lemma_none_named(args.skip(1), i - 1);
    }
}

/// So the arguments with it are of the same parameters, each once.
proof fn lemma_push_only(args: Seq<(Text, Arg)>, v: Arg, parameters: Seq<Text>)
    requires
        argument(args, "as"@) is None,
        of_parameters(args, parameters),
        once_each(args),
        parameters.contains("as"@),
    ensures
        of_parameters(args.push(("as"@, v)), parameters),
        once_each(args.push(("as"@, v))),
{
    let pushed = args.push(("as"@, v));
    assert forall|i: int| 0 <= i < pushed.len() implies parameters.contains(
        (#[trigger] pushed[i]).0,
    ) by {
        if i < args.len() {
            assert(pushed[i] == args[i]);
        }
    }
    assert forall|i: int, j: int|
        #![trigger pushed[i], pushed[j]]
        0 <= i < pushed.len() && 0 <= j < pushed.len() && pushed[i].0 == pushed[j].0 implies i
        == j by {
        if i < args.len() {
            lemma_none_named(args, i);
            assert(pushed[i] == args[i]);
        }
        if j < args.len() {
            lemma_none_named(args, j);
            assert(pushed[j] == args[j]);
        }
        if i < args.len() && j < args.len() {
            assert(args[i].0 == args[j].0);
        }
    }
}

} // verus!

/// The column of `name := f()`, which "is rewritten to specify the as= argument"
/// (syntax-fields), where `f()` is `count()`, `min()`, `max()` or `avg()` and has no `as`
/// of its own. A list with a `sum()` so named has another plan, and has no proof.
#[verus_spec(r =>
    requires
        _item.is == Given::Assign(*assignment),
    ensures
        r matches Some(columns) ==> written_as(*_item, columns@),
)]
fn assigned_columns(_item: &Arg, assignment: &Assignment) -> Option<Vec<Column>> {
    let Kind::Call(call) = &assignment.value.is else {
        return None;
    };
    if call.negated || given(call, "as").is_some() {
        return None;
    }
    let text = text_written(&assignment.field)?;
    let name = bare(text.as_str());
    if name.is_empty() {
        return None;
    }
    let greatest = call.name.as_str() == "max";
    let of = if call.name.as_str() == "count" {
        let (_, of) = count_asked(call)?;
        Function::Count(of, false)
    } else if greatest || call.name.as_str() == "min" {
        let (_, field) = extreme_asked(call, greatest)?;
        Function::Furthest(field, greatest)
    } else if call.name.as_str() == "avg" {
        let (_, field) = mean_asked(call)?;
        Function::Mean(field)
    } else {
        return None;
    };
    let column = Column {
        name,
        of,
        at: call.at,
    };
    proof! {
        reveal_strlit("count");
        reveal_strlit("sum");
        reveal_strlit("avg");
        reveal_strlit("min");
        reveal_strlit("max");
        reveal_strlit("field");
        reveal_strlit("distinct");
        reveal_strlit("as");
        assert("count"@.len() == 5 && "field"@.len() == 5 && "distinct"@.len() == 8
            && "as"@.len() == 2);
        assert("sum"@[0] == 's' && "avg"@[0] == 'a' && "min"@[0] == 'm' && "max"@[0] == 'm');
        assert("min"@[1] == 'i' && "max"@[1] == 'a');
        if column.of is Furthest {
            assert(call.name@ == if greatest { "max"@ } else { "min"@ });
            assert(call.name@ != "count"@);
        }
        if column.of is Mean {
            assert(call.name@ == "avg"@);
            assert(call.name@ != "count"@);
            assert(call.name@ != "min"@ && call.name@ != "max"@);
        }
        let args = args_of(*call);
        let v = *assignment.field;
        let pushed = args.push(("as"@, v));
        assert(name_in(v) == Some(column.name@));
        lemma_push_named(args, v, "field"@);
        lemma_push_named(args, v, "as"@);
        lemma_push_named(args, v, "distinct"@);
        let three = seq!["field"@, "distinct"@, "as"@];
        let two = seq!["field"@, "as"@];
        assert(three[2] == "as"@ && two[1] == "as"@);
        if column.of is Count {
            assert(of_parameters(args, three) && once_each(args));
            lemma_push_only(args, v, three);
        } else {
            assert(of_parameters(args, two) && once_each(args));
            lemma_push_only(args, v, two);
        }
        assert forall|cols: Layout, depth: nat| depth < DEPTH implies (#[trigger] item_reading(
            cols,
            *_item,
            depth,
        ) matches Some(reading) && reads_as_column(reading, column.name@, worth_of(column))) by {
            reveal_with_fuel(item_reading, 2);
            reveal_with_fuel(called_reading, 2);
        }
    }
    proof_decl! { let ghost one = column; }
    let columns = vec![column];
    proof! {
        assert(columns@ =~= seq![one]);
        assert(names_of(columns@) =~= seq![one.name@]);
        assert(worths_of(columns@) =~= seq![worth_of(one)]);
    }
    Some(columns)
}

/// The columns of the function that an item of a list is, where it is one that is proved
/// here.
#[verus_spec(r =>
    ensures
        r matches Some(columns) ==> written_as(*item, columns@),
)]
pub(super) fn columns_of_item(item: &Arg) -> Option<Vec<Column>> {
    if let Given::Assign(assignment) = &item.is {
        return assigned_columns(item, assignment);
    }
    let Given::Expr(x) = &item.is else {
        return None;
    };
    let Kind::Call(call) = &x.is else {
        return None;
    };
    if call.negated {
        return None;
    }
    if call.name.as_str() == "selectLast" {
        return latest_columns(item, call);
    }
    if call.name.as_str() == "collect" {
        return super::collects::collect_columns(item, call);
    }
    let greatest = call.name.as_str() == "max";
    let (name, of) = if call.name.as_str() == "count" {
        match count_asked(call) {
            Some((name, of)) => (name, Function::Count(of, false)),
            None => {
                let (name, of) = count_written(call, true)?;
                (name, Function::Count(of, true))
            }
        }
    } else if greatest || call.name.as_str() == "min" {
        let (name, field) = extreme_asked(call, greatest)?;
        (name, Function::Furthest(field, greatest))
    } else if call.name.as_str() == "sum" {
        let (name, field) = sum_asked(call)?;
        (name, Function::Sum(field))
    } else if call.name.as_str() == "avg" {
        let (name, field) = mean_asked(call)?;
        (name, Function::Mean(field))
    } else {
        return None;
    };
    let column = Column {
        name,
        of,
        at: call.at,
    };
    proof! {
        reveal_strlit("count");
        reveal_strlit("sum");
        reveal_strlit("avg");
        reveal_strlit("min");
        reveal_strlit("max");
        assert("count"@.len() == 5);
        assert("sum"@[0] == 's' && "avg"@[0] == 'a' && "min"@[0] == 'm' && "max"@[0] == 'm');
        assert("min"@[1] == 'i' && "max"@[1] == 'a');
        if column.of is Furthest {
            assert(call.name@ == if greatest { "max"@ } else { "min"@ });
            assert(call.name@ != "count"@);
        }
        if column.of is Sum {
            assert(call.name@ == "sum"@);
            assert(call.name@ != "count"@ && call.name@ != "avg"@);
            assert(call.name@ != "min"@ && call.name@ != "max"@);
        }
        if column.of is Mean {
            assert(call.name@ == "avg"@);
            assert(call.name@ != "count"@);
            assert(call.name@ != "min"@ && call.name@ != "max"@);
        }
        assert forall|cols: Layout, depth: nat| depth < DEPTH implies (#[trigger] item_reading(
            cols,
            *item,
            depth,
        ) matches Some(reading) && reads_as_column(reading, column.name@, worth_of(column))) by {
            reveal_with_fuel(item_reading, 2);
            reveal_with_fuel(called_reading, 2);
        }
    }
    proof_decl! { let ghost one = column; }
    let columns = vec![column];
    proof! {
        assert(columns@ =~= seq![one]);
        assert(names_of(columns@) =~= seq![one.name@]);
        assert(worths_of(columns@) =~= seq![worth_of(one)]);
    }
    Some(columns)
}

/// The name of the column and the field of a call of `sum()`.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r matches Some(asked) ==> asked.0@.len() > 0 && asked.1@.len() > 0 && (one_field_read(
            OneField::Sum,
            aggregates::sum_as(),
            args_of(*call),
            call.stray,
        ) matches Some(reading) && reads_as_column(
            reading,
            asked.0@,
            Worth::Sum(asked.1@),
        )),
        r matches Some(asked) ==> field_in(args_of(*call), "field"@) == Some(asked.1@),
)]
pub(super) fn sum_asked(call: &Call) -> Option<(String, String)> {
    proof! {
        reveal_strlit("field");
        reveal_strlit("as");
        reveal_strlit("_sum");
    }
    let parameters = ["field", "as"];
    if call.stray || !each_once(call, &parameters) {
        return None;
    }
    proof! {
        assert(parameters@.map_values(|one: &str| one@) =~= seq!["field"@, "as"@]);
    }
    let name = match given(call, "as") {
        Some(arg) => {
            let text = text_written(arg)?;
            bare(text.as_str())
        }
        None => "_sum".to_owned(),
    };
    let arg = given(call, "field")?;
    let of = match field_written(arg) {
        Some(of) if !of.is_empty() => of,
        _ => return None,
    };
    if name.is_empty() {
        return None;
    }
    Some((name, of))
}

/// The columns of a call of `selectLast()`: one for each field that it names.
#[verus_spec(r =>
    requires
        _item.is matches Given::Expr(x) && x.is matches Kind::Call(c) && c == *call,
        !call.negated,
        call.name@ == "selectLast"@,
    ensures
        r matches Some(columns) ==> written_as(*_item, columns@),
)]
fn latest_columns(_item: &Arg, call: &Call) -> Option<Vec<Column>> {
    let fields = latest_fields(call)?;
    let mut columns: Vec<Column> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= fields@.len(),
            columns@.len() == i,
            forall|k: int| 0 <= k < fields@.len() ==> (#[trigger] fields@[k])@.len() > 0,
            forall|k: int|
                0 <= k < i ==> (#[trigger] columns@[k]).name@ == fields@[k]@ && (columns@[k].of matches Function::Latest(
                    f,
                ) && f@ == fields@[k]@),
        decreases fields@.len() - i,
    ))]
    while i < fields.len() {
        let name = fields[i].clone();
        let field = fields[i].clone();
        columns.push(Column {
            name,
            of: Function::Latest(field),
            at: call.at,
        });
        i += 1;
    }
    proof! {
        reveal_strlit("count");
        reveal_strlit("sum");
        reveal_strlit("avg");
        reveal_strlit("min");
        reveal_strlit("max");
        reveal_strlit("stats");
        reveal_strlit("range");
        reveal_strlit("stdDev");
        reveal_strlit("percentile");
        reveal_strlit("collect");
        reveal_strlit("groupBy");
        reveal_strlit("selectLast");
        reveal_strlit("appendAggregation");
        reveal_strlit("selectFromMax");
        reveal_strlit("selectFromMin");
        assert("selectLast"@.len() == 10);
        assert("count"@.len() == 5);
        assert("sum"@[0] == 's' && "avg"@[0] == 'a' && "min"@[0] == 'm' && "max"@[0] == 'm');
        assert("selectLast"@[0] == 's' && "percentile"@[0] == 'p');
        assert("selectLast"@[1] == 'e');
        assert(call.name@ != "count"@ && call.name@ != "avg"@);
        assert(call.name@ != "min"@ && call.name@ != "max"@);
        assert(call.name@ != "percentile"@ && call.name@ != "collect"@);
        assert(one_field_of(call.name@) is None);
        let all = texts_of(fields@);
        let (names, worths) = (names_of(columns@), worths_of(columns@));
        assert(names =~= all);
        assert(typed(names, worths) =~= texts(all));
        assert forall|k: int| 0 <= k < names.len() implies #[trigger] worths[k] == Worth::Latest(
            names[k],
        ) by {
            assert(worths[k] == worth_of(columns@[k]));
        }
        assert forall|k: int| 0 <= k < columns@.len() implies (#[trigger] columns@[k]).name@.len()
            > 0 && named(columns@[k].of) by {
            assert(fields@[k]@.len() > 0);
        }
        assert forall|cols: Layout, depth: nat| depth < DEPTH implies (#[trigger] item_reading(
            cols,
            *_item,
            depth,
        ) matches Some(reading) && reads_as_columns(reading, names, worths)) by {
            reveal_with_fuel(item_reading, 2);
            reveal_with_fuel(called_reading, 2);
            assert(item_reading(cols, *_item, depth) == select_last_read(args_of(*call), call.stray));
            let reading = select_last_read(args_of(*call), call.stray)->Some_0;
            assert(reads_as_latest(reading, names, worths));
        }
    }
    Some(columns)
}

/// The fields of a call of `selectLast()` that names fields and nothing else.
#[verus_spec(r =>
    ensures
        r matches Some(fields) ==> fields@.len() > 0 && (forall|k: int|
            0 <= k < fields@.len() ==> (#[trigger] fields@[k])@.len() > 0) && fields_in(
            args_of(*call),
            "fields"@,
        ) == Some(texts_of(fields@)) && only(args_of(*call), call.stray, seq!["fields"@]),
)]
pub(super) fn latest_fields(call: &Call) -> Option<Vec<String>> {
    let parameters = ["fields"];
    if call.stray || !each_once(call, &parameters) {
        return None;
    }
    proof! {
        reveal_strlit("fields");
        assert(parameters@.map_values(|one: &str| one@) =~= seq!["fields"@]);
    }
    given(call, "fields")?;
    let names = names_written(call, "fields")?;
    if names.is_empty() {
        return None;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] names@[k])@.len() > 0,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        if names[i].is_empty() {
            return None;
        }
        i += 1;
    }
    Some(names)
}

/// Whether no name stands twice.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r ==> texts_of(names@).no_duplicates(),
)]
pub(super) fn each_once_named(names: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|k: int, l: int|
                0 <= k < i && k < l < names@.len() ==> (#[trigger] names@[k])@ != (#[trigger] names@[l])@,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        let mut j = i + 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < names@.len(),
                i < j <= names@.len(),
                forall|l: int| i < l < j ==> names@[i as int]@ != (#[trigger] names@[l])@,
            decreases names@.len() - j,
        ))]
        while j < names.len() {
            if names[i].as_str() == names[j].as_str() {
                return false;
            }
            j += 1;
        }
        i += 1;
    }
    proof! {
        assert forall|k: int, l: int|
            0 <= k < texts_of(names@).len() && 0 <= l < texts_of(names@).len() && k != l implies texts_of(
            names@,
        )[k] != texts_of(names@)[l] by {
            if k < l {
                assert(names@[k]@ != names@[l]@);
            } else {
                assert(names@[l]@ != names@[k]@);
            }
        }
    }
    true
}

/// Whether a column of the list has this name.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == names_of(columns@).contains(name@),
)]
pub(super) fn named_already(columns: &[Column], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] columns@[k]).name@ != name@,
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        if columns[i].name.as_str() == name {
            proof! { assert(names_of(columns@)[i as int] == name@); }
            return true;
        }
        i += 1;
    }
    proof! {
        if names_of(columns@).contains(name@) {
            let k = choose|k: int| 0 <= k < names_of(columns@).len() && names_of(columns@)[k] == name@;
            assert(columns@[k].name@ != name@);
        }
    }
    false
}

/// The columns of a list that is proved here: two functions at least, under names that
/// differ.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r matches Some(columns) ==> all_written(items@, columns@),
)]
fn columns_asked(items: &[Arg]) -> Option<Vec<Column>> {
    if items.len() < 2 {
        return None;
    }
    columns_read(items)
}

/// The columns of a list of functions that are proved here, under names that differ.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r matches Some(columns) ==> all_written(items@, columns@),
)]
pub(super) fn columns_read(items: &[Arg]) -> Option<Vec<Column>> {
    let mut columns: Vec<Column> = Vec::new();
    proof_decl! { let ghost mut cuts: Seq<int> = seq![0int]; }
    proof! { lemma_no_run(); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= items@.len(),
            own_names(names_of(columns@)),
            is_cut(cuts, i as nat, columns@.len()),
            forall|k: int|
                #![trigger items@[k]]
                0 <= k < i ==> written_as(items@[k], columns@.subrange(cuts[k], cuts[k + 1])),
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        let mut more = columns_of_item(&items[i])?;
        proof_decl! { let ghost (before, run) = (columns@, more@); }
        take_columns(&mut columns, &mut more)?;
        proof! {
            let was = cuts;
            assert(columns@.len() == before.len() + run.len() && run.len() > 0);
            lemma_more_run(was, i as nat, before.len(), columns@.len());
            cuts = was.push(columns@.len() as int);
            assert(was.len() == i + 1 && was[i as int] == before.len()) by {
                reveal_with_fuel(is_cut, 1);
            }
            assert forall|k: int| #![trigger items@[k]] 0 <= k < i + 1 implies written_as(
                items@[k],
                columns@.subrange(cuts[k], cuts[k + 1]),
            ) by {
                if k < i {
                    lemma_run(was, i as nat, before.len(), k);
                    assert(cuts[k] == was[k] && cuts[k + 1] == was[k + 1]);
                    assert(columns@.subrange(was[k], was[k + 1]) =~= before.subrange(
                        was[k],
                        was[k + 1],
                    ));
                } else {
                    assert(columns@.subrange(cuts[k], cuts[k + 1]) =~= run);
                }
            }
        }
        i += 1;
    }
    proof! { assert(written_in(items@, columns@, cuts)); }
    Some(columns)
}

/// Puts the columns of one function behind those of a list, where no name is there twice.
#[verus_verify]
#[verus_spec(r =>
    requires
        own_names(names_of(old(columns)@)),
        forall|k: int| 0 <= k < old(more)@.len() ==> (#[trigger] old(more)@[k]).name@.len() > 0,
    ensures
        r is Some ==> final(columns)@ == old(columns)@ + old(more)@ && own_names(
            names_of(final(columns)@),
        ),
)]
pub(super) fn take_columns(columns: &mut Vec<Column>, more: &mut Vec<Column>) -> Option<()> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= more@.len(),
            more@ == old(more)@,
            columns@ == old(columns)@,
            own_names(names_of(columns@)),
            forall|k: int| 0 <= k < i ==> !names_of(columns@).contains((#[trigger] more@[k]).name@),
            forall|a: int, b: int|
                0 <= a < i && 0 <= b < i && a != b ==> (#[trigger] more@[a]).name@ != (
                #[trigger] more@[b]).name@,
        decreases more@.len() - i,
    ))]
    while i < more.len() {
        if named_already(columns.as_slice(), more[i].name.as_str()) {
            return None;
        }
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= i < more@.len(),
                forall|a: int| 0 <= a < k ==> (#[trigger] more@[a]).name@ != more@[i as int].name@,
            decreases i - k,
        ))]
        while k < i {
            if more[k].name == more[i].name {
                return None;
            }
            k += 1;
        }
        i += 1;
    }
    proof_decl! { let ghost (before, run) = (columns@, more@); }
    columns.append(more);
    proof! {
        let names = names_of(columns@);
        assert(names =~= names_of(before) + names_of(run));
        assert forall|a: int, b: int|
            0 <= a < names.len() && 0 <= b < names.len() && a != b implies names[a] != names[b] by {
            let n = before.len() as int;
            if a < n && b >= n {
                assert(names_of(before).contains(names[a]));
                assert(names[b] == run[b - n].name@);
            } else if b < n && a >= n {
                assert(names_of(before).contains(names[b]));
                assert(names[a] == run[a - n].name@);
            } else if a >= n {
                assert(names[a] == run[a - n].name@ && names[b] == run[b - n].name@);
            } else {
                assert(names[a] == names_of(before)[a] && names[b] == names_of(before)[b]);
            }
        }
        assert forall|k: int| 0 <= k < names.len() implies (#[trigger] names[k]).len() > 0 by {
            if k < before.len() {
                assert(names[k] == names_of(before)[k]);
            } else {
                assert(names[k] == run[k - before.len()].name@);
            }
        }
    }
    Some(())
}

/// Whether there is a `selectLast()` among the columns of a list.
#[verus_verify]
#[verus_spec(r =>
    ensures
        !r ==> forall|k: int| 0 <= k < columns@.len() ==> !((#[trigger] columns@[k]).of is Latest),
)]
pub(super) fn latest_among(columns: &[Column]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            forall|k: int| 0 <= k < i ==> !((#[trigger] columns@[k]).of is Latest),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        if let Function::Latest(_) = &columns[i].of {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether there is a count among the columns of a list.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < columns@.len() && noughted(#[trigger] worth_of(columns@[i])),
)]
pub(super) fn noughts_among(columns: &[Column]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            forall|k: int| 0 <= k < i ==> !noughted(#[trigger] worth_of(columns@[k])),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        if let Function::Count(..) | Function::Sum(_) = &columns[i].of {
            proof! { assert(noughted(worth_of(columns@[i as int]))); }
            return true;
        }
        i += 1;
    }
    false
}

#[verus_verify]
impl Lowerer<'_> {
    /// A count as it stands in the row of a list: nothing where the row counts no events and
    /// the open value says that such a count gives no row.
    #[verus_spec(r =>
        ensures
            takes_noughts(r, column_of(name@), column_of(rows@)),
    )]
    fn nought(&self, name: &str, rows: &str, at: ByteSpan) -> Term {
        let column = stored(name);
        let seen = stored(rows);
        let counted = Term::field(&seen, None);
        proof_decl! { let ghost counted_made = counted; }
        let counted = placed::term(&self.s, counted, at);
        proof_decl! { let ghost counted_g = counted; }
        let zero = self.whole(0, at);
        proof_decl! { let ghost zero_g = zero; }
        let none = self.holds(counted, Op::Eq(None), zero, at);
        proof_decl! { let ghost none_g = none; }
        let read = Term::field(&column, None);
        proof_decl! { let ghost read_made = read; }
        let read = placed::term(&self.s, read, at);
        proof_decl! { let ghost read_g = read; }
        let missing = Term::constant(Constant::Missing);
        proof_decl! { let ghost missing_made = missing; }
        let missing = placed::term(&self.s, missing, at);
        proof_decl! { let ghost missing_g = missing; }
        let why = self.open_value("empty_aggregate");
        let open = Term::open(&why, read, missing);
        proof_decl! { let ghost open_made = open; }
        let open = placed::term(&self.s, open, at);
        proof_decl! { let ghost open_g = open; }
        let other = Term::field(&column, None);
        proof_decl! { let ghost other_made = other; }
        let other = placed::term(&self.s, other, at);
        proof_decl! { let ghost other_g = other; }
        let cases = vec![(none, open)];
        proof_decl! { let ghost cases_g = cases@; }
        let value = Term::choose(cases, Some(other));
        proof_decl! { let ghost value_g = value; }
        let r = placed::term(&self.s, value, at);
        proof! {
            reveal_strlit("cql:");
            reveal_strlit("empty_aggregate");
            reveal_strlit("cql:empty_aggregate");
            assert("cql:"@ + "empty_aggregate"@ =~= "cql:empty_aggregate"@);
            let (c, n) = (column@, seen@);
            assert(c == column_of(name@) && n == column_of(rows@));
            assert forall|w: World, here: Scope|
                holds(here.row, n) && value_at(here.row, n) is Int && holds(here.row, c) && one(
                    value_at(here.row, c),
                ) == value_at(here.row, c) implies #[trigger] worth(
                w,
                r,
                here,
                nought_of(w.env, here.row, c, n),
            ) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies crate::told::gives(
                    w,
                    x,
                    here,
                    nought_of(w.env, here.row, c, n),
                ) by {
                    assert(says_term(value_g.formal(), x));
                    let ps = x->Choose_0;
                    let other_x = x->Choose_1;
                    assert(cases_g.len() == 1 && cases_g[0] == (none_g, open_g));
                    assert(crate::made::cases_say(cases_g, ps));
                    assert(crate::made::says(cases_g[0].0.formal(), ps[0].0));
                    assert(says_term(cases_g[0].1.formal(), ps[0].1));
                    let last = *other_x->0;
                    assert(says_term(other_g.formal(), last));
                    assert(says_term(other_made.formal(), last));
                    assert(says_term(open_made.formal(), ps[0].1));
                    let open_x = ps[0].1->Open_0;
                    let of = open_x.candidates->0;
                    assert(says_term(read_g.formal(), of[0]));
                    assert(says_term(read_made.formal(), of[0]));
                    assert(says_term(missing_g.formal(), of[1]));
                    assert(says_term(missing_made.formal(), of[1]));
                    assert forall|y: means::Term| #[trigger] says_term(counted_g.formal(), y) implies y == means::Term::Field(
                        n,
                        None,
                    ) by {
                        assert(says_term(counted_made.formal(), y));
                    }
                    lemma_nought_taken(
                        w,
                        here,
                        ps,
                        other_x,
                        counted_g,
                        zero_g,
                        missing_g,
                        c,
                        n,
                    );
                }
            }
        }
        r
    }

    /// Whether the fields whose different values the columns count are all told apart by
    /// their texts.
    #[verus_spec(r =>
        ensures
            r ==> texts_told(columns@, cols.layout()),
    )]
    pub(super) fn counts_texts(&self, columns: &[Column], cols: &Columns, at: ByteSpan) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= columns@.len(),
                forall|k: int|
                    #![trigger columns@[k]]
                    0 <= k < i ==> (columns@[k].of matches Function::Count(Some(f), true)
                        ==> !known_number(cols.layout(), f@)) && (columns@[k].of matches Function::Collected(f, _)
                        ==> !known_number(cols.layout(), f@)) && (columns@[k].of matches Function::Sum(f)
                        ==> !known_number(cols.layout(), f@)),
            decreases columns@.len() - i,
        ))]
        while i < columns.len() {
            if let Function::Count(Some(field), true) = &columns[i].of {
                let (_, numeric) = self.read(field.as_str(), cols, at);
                proof! {
                    let q = flow::asked(arbitrary(), self.query@, cols.layout(), Seq::empty());
                    lemma_known_number(q, field@);
                    assert(numeric == crate::cql::meaning::is_number(q, field@));
                }
                if numeric {
                    return false;
                }
            }
            // A numeric field may hold computed whole numbers past 2^53 (#6033).
            if let Function::Sum(field) = &columns[i].of {
                let (_, numeric) = self.read(field.as_str(), cols, at);
                proof! {
                    let q = flow::asked(arbitrary(), self.query@, cols.layout(), Seq::empty());
                    lemma_known_number(q, field@);
                    assert(numeric == crate::cql::meaning::is_number(q, field@));
                }
                if numeric {
                    return false;
                }
            }
            if let Function::Collected(field, _) = &columns[i].of {
                let (_, numeric) = self.read(field.as_str(), cols, at);
                proof! {
                    let q = flow::asked(arbitrary(), self.query@, cols.layout(), Seq::empty());
                    lemma_known_number(q, field@);
                    assert(numeric == crate::cql::meaning::is_number(q, field@));
                }
                if numeric {
                    return false;
                }
            }
            i += 1;
        }
        true
    }

    /// The aggregate that is `count()` of the different values of a field, under the name of
    /// its column, at its place: an estimate, as the vendor says it may be.
    #[verus_spec(r =>
        with
            Ghost(s): Ghost<flow::Shape>,
        requires
            s.query == self.query@,
            s.cols == cols.layout(),
            name@.len() > 0,
            of@.len() > 0,
            !known_number(cols.layout(), of@),
        ensures
            flow::folds::says_of(self.plans(), s, r.formal(), column_of(name@), says_distinct(of@)),
            says_in(self.plans(), s, r.formal(), column_of(name@), says_distinct(of@)),
    )]
    pub(super) fn distinct_aggregate(
        &self,
        name: &str,
        of: &str,
        cols: &Columns,
        at: ByteSpan,
    ) -> Aggregate {
        let column = stored(name);
        let read = self.key(of, cols, at);
        proof_decl! { let ghost term = read; }
        proof! {
            lemma_plans_vendors(*self);
            lemma_worth_there(self.plans(), self.query@, cols.layout(), term, text_said(of@));
        }
        let aggregate = Aggregate::new(&column, Agg::Distinct(read));
        proof_decl! { let ghost bare = aggregate.formal(); }
        // "For distinct values, estimates may be given" (functions-count).
        let aggregate = aggregate.estimate(Some(("typical", int(2))));
        proof_decl! { let ghost estimated = aggregate.formal(); }
        let aggregate = aggregate.at(self.s.place(at), self.s.via());
        proof! {
            assert(column@ == column_of(name@));
            let says = opentide_semantics::canonical::get(estimated, "estimate"@)->Some_0;
            lemma_says_distinct(
                self.plans(),
                s,
                aggregate.formal(),
                estimated,
                says,
                column@,
                of@,
                term,
            );
        }
        aggregate
    }

    /// The aggregate of each column of a list, of rows with these columns.
    #[verus_spec(r =>
        with
            Ghost(s): Ghost<flow::Shape>,
        requires
            s.query == self.query@,
            s.cols == cols.layout(),
            forall|k: int| 0 <= k < columns@.len() ==> (#[trigger] columns@[k]).name@.len() > 0 && named(columns@[k].of),
            forall|k: int|
                #![trigger columns@[k]]
                0 <= k < columns@.len() ==> (columns@[k].of matches Function::Latest(f) ==> columns@[k].name@
                    == f@ && !s.cols.made.contains(column_of("@timestamp"@))
                    && !s.cols.lists.contains(column_of("@timestamp"@))),
            texts_told(columns@, s.cols),
        ensures
            r@.len() == columns@.len(),
            forall|k: int|
                0 <= k < columns@.len() ==> says_in(
                    self.plans(),
                    s,
                    (#[trigger] r@[k]).formal(),
                    column_of(grouped_as(columns@[k], scratch@)),
                    grouped_said(columns@[k]),
                ) && (!scratched(columns@[k].of) ==> flow::folds::says_of(
                    self.plans(),
                    s,
                    r@[k].formal(),
                    column_of(columns@[k].name@),
                    said_by(worth_of(columns@[k])),
                )),
    )]
    pub(super) fn column_aggregates(
        &self,
        columns: &[Column],
        scratch: &str,
        cols: &Columns,
    ) -> Vec<Aggregate> {
        proof_decl! {
            let ghost (query, plans) = (self.query@, self.plans());
            let ghost cols_g = cols.layout();
        }
        let mut aggs: Vec<Aggregate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= columns@.len(),
                aggs@.len() == i,
                s.cols == cols_g,
                cols_g == cols.layout(),
                s.query == query,
                query == self.query@,
                plans == self.plans(),
                forall|k: int| 0 <= k < columns@.len() ==> (#[trigger] columns@[k]).name@.len() > 0 && named(columns@[k].of),
                forall|k: int|
                    #![trigger columns@[k]]
                    0 <= k < columns@.len() ==> (columns@[k].of matches Function::Latest(f) ==> columns@[k].name@
                        == f@ && !s.cols.made.contains(column_of("@timestamp"@))
                        && !s.cols.lists.contains(column_of("@timestamp"@))),
                texts_told(columns@, s.cols),
                forall|k: int|
                    0 <= k < i ==> says_in(
                        plans,
                        s,
                        (#[trigger] aggs@[k]).formal(),
                        column_of(grouped_as(columns@[k], scratch@)),
                        grouped_said(columns@[k]),
                    ) && (!scratched(columns@[k].of) ==> flow::folds::says_of(
                        plans,
                        s,
                        aggs@[k].formal(),
                        column_of(columns@[k].name@),
                        said_by(worth_of(columns@[k])),
                    )),
            decreases columns@.len() - i,
        ))]
        while i < columns.len() {
            let column = &columns[i];
            proof! { assert(columns@[i as int].name@.len() > 0 && named(columns@[i as int].of)); }
            match &column.of {
                Function::Collected(field, _) => {
                    proof! { assert(!known_number(cols.layout(), field@)); }
                    proof_with! { Ghost(s) }
                    let made = self.collected_aggregate(scratch, field.as_str(), cols, column.at);
                    aggs.push(made);
                }
                Function::Sum(field) => {
                    proof_with! { Ghost(s) }
                    let made = self.sum_aggregate(scratch, field.as_str(), cols, column.at);
                    aggs.push(made);
                }
                Function::Furthest(field, greatest) => {
                    proof_with! { Ghost(s) }
                    let made = self.extreme_aggregate(
                        column.name.as_str(),
                        field.as_str(),
                        *greatest,
                        cols,
                        column.at,
                    );
                    aggs.push(made);
                }
                Function::Mean(field) => {
                    proof_with! { Ghost(s) }
                    let made =
                        self.mean_aggregate(column.name.as_str(), field.as_str(), cols, column.at);
                    aggs.push(made);
                }
                Function::Latest(field) => {
                    proof! { assert(columns@[i as int].name@ == field@); }
                    proof_with! { Ghost(s) }
                    let made = self.latest_aggregate(field.as_str(), cols, column.at);
                    aggs.push(made);
                }
                Function::Count(Some(field), true) => {
                    proof! { assert(columns@[i as int].of is Count); }
                    let name = column.name.as_str();
                    proof_with! { Ghost(s) }
                    let made = self.distinct_aggregate(name, field.as_str(), cols, column.at);
                    aggs.push(made);
                }
                Function::Count(of, _) => {
                    proof! { assert(column.of matches Function::Count(_, distinct) && (distinct ==> of is None)); }
                    let name = column.name.as_str();
                    proof_with! { Ghost(s) }
                    let made = self.count_aggregate(name, of.as_ref(), cols, column.at);
                    aggs.push(made);
                }
            }
            i += 1;
        }
        aggs
    }

    /// `[f(), g()]` as a stage, where it is one that is proved here. Else the flow is as it
    /// was.
    #[verus_spec(r =>
        requires
            old(flow).told(old(self).query@, old(self).plans()),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            r ==> final(flow).told(final(self).query@, final(self).plans()) && staged(*final(flow))
                && old(self).depth < DEPTH && (list_reading(
                old(flow).cols.layout(),
                items@,
                old(self).depth as nat,
            ) matches Some(reading) && final(flow).may() == flow::behind(
                old(flow).may(),
                alone(reading),
            ) && final(flow).cols.layout() == sets_in(gathered(), reading.columns)),
            !r ==> *final(flow) == *old(flow),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[expect(clippy::too_many_lines, reason = "most of its lines are its proof")]
    fn list_step(&mut self, items: &[Arg], flow: &mut Flow, at: ByteSpan) -> bool {
        if self.depth >= DEPTH {
            return false;
        }
        let Some(columns) = columns_asked(items) else {
            return false;
        };
        if latest_among(columns.as_slice()) && !events_by_time(&flow.cols) {
            return false;
        }
        if !one_collected(columns.as_slice()) {
            return false;
        }
        let collected = collected_at(columns.as_slice());
        if !self.counts_texts(columns.as_slice(), &flow.cols, at) {
            return false;
        }
        let counts = noughts_among(columns.as_slice());
        // The texts of `collect()` are listed under a name that no query writes.
        let scratch = if collected.is_some() {
            let scratch = self.name("values");
            if scratch.is_empty() || named_already(columns.as_slice(), scratch.as_str()) {
                return false;
            }
            scratch
        } else {
            String::new()
        };
        // The count of all rows stands under a name that no query writes.
        let rows = if counts {
            let rows = self.name("rows");
            if rows.is_empty()
                || named_already(columns.as_slice(), rows.as_str())
                || rows.as_str() == scratch.as_str()
            {
                return false;
            }
            rows
        } else {
            String::new()
        };
        proof_decl! {
            let ghost was = *flow;
            let ghost (query, plans) = (self.query@, self.plans());
            let ghost s = was.shape(query);
            let ghost cols_g = flow.cols.layout();
            let ghost names = names_of(columns@);
            let ghost worths = worths_of(columns@);
        }
        proof! {
            lemma_columns_named(items@, columns@);
        }
        proof! {
            lemma_read_items(cols_g, items@, self.depth as nat, columns@);
            lemma_latest_names(cols_g, items@, self.depth as nat, columns@);
        }
        proof_with! { Ghost(s) }
        let mut aggs = self.column_aggregates(columns.as_slice(), scratch.as_str(), &flow.cols);
        proof_decl! { let ghost functions = aggs@; }
        if counts {
            let column = stored(rows.as_str());
            let aggregate = Aggregate::new(&column, Agg::Rows);
            let aggregate = aggregate.at(self.s.place(at), self.s.via());
            proof! {
                assert(column@ == column_of(rows@));
                flow::folds_count::lemma_says_all(plans, s, aggregate.formal(), column@);
            }
            aggs.push(aggregate);
        }
        proof_decl! {
            let ghost listed = aggs@.map_values(|one: Aggregate| crate::form::Value::formal(one));
            let ghost on = OnEmpty::Row.formal();
        }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost under = input.formal(); }
        let group = input.group(Keys::None, aggs, OnEmpty::Row);
        proof_decl! { let ghost node = group.formal(); }
        proof! {
            assert(Keys::<(String, crate::form::Term)>::None.of() =~= Seq::empty());
            assert(crate::made::each_pair(Seq::<(String, crate::form::Term)>::empty())->List_0 =~= Seq::empty());
            lemma_list_node(node, under, listed, on);
        }
        flow.plan = placed::plan(&self.s, group, at);
        let mut set: Vec<(String, Term)> = Vec::new();
        proof_decl! { let ghost mut counted_at: Seq<int> = Seq::empty(); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= columns@.len(),
                set@.len() == counted_at.len(),
                counted_at.no_duplicates(),
                forall|k: int|
                    0 <= k < counted_at.len() ==> 0 <= #[trigger] counted_at[k] < i
                        && noughted(worth_of(columns@[counted_at[k]])),
                forall|j: int|
                    0 <= j < i && noughted(#[trigger] worth_of(columns@[j])) ==> counted_at.contains(j),
                forall|k: int|
                    0 <= k < counted_at.len() ==> (#[trigger] set@[k]).0@ == column_of(
                        columns@[counted_at[k]].name@,
                    ) && takes_noughts(
                        set@[k].1,
                        column_of(columns@[counted_at[k]].name@),
                        column_of(rows@),
                    ),
            decreases columns@.len() - i,
        ))]
        while i < columns.len() {
            if let Function::Count(..) | Function::Sum(_) = &columns[i].of {
                let value = self.nought(columns[i].name.as_str(), rows.as_str(), at);
                proof_decl! {
                    let ghost (was_at, was_set) = (counted_at, set@);
                }
                set.push((stored(columns[i].name.as_str()), value));
                proof! {
                    counted_at = was_at.push(i as int);
                    assert(counted_at[was_at.len() as int] == i);
                    assert forall|j: int|
                        0 <= j < i + 1 && noughted(#[trigger] worth_of(columns@[j])) implies counted_at.contains(j) by {
                        if j < i {
                            let k = was_at.index_of(j);
                            assert(counted_at[k] == j);
                        } else {
                            assert(counted_at[was_at.len() as int] == j);
                        }
                    }
                    assert forall|k: int|
                        0 <= k < counted_at.len() implies (#[trigger] set@[k]).0@ == column_of(
                        columns@[counted_at[k]].name@,
                    ) && takes_noughts(
                        set@[k].1,
                        column_of(columns@[counted_at[k]].name@),
                        column_of(rows@),
                    ) by {
                        if k < was_at.len() {
                            assert(set@[k] == was_set[k]);
                            assert(counted_at[k] == was_at[k]);
                        }
                    }
                }
            }
            i += 1;
        }
        proof_decl! {
            let ghost grouped_g = flow.plan.formal();
            let ghost mut set_c: Seq<(String, Term)> = Seq::empty();
            let ghost mut mapped_c = grouped_g;
            let ghost mut again_c = grouped_g;
            let ghost mut dropped_c = grouped_g;
            let ghost mut gone_c: Seq<String> = Seq::empty();
        }
        if let Some(c) = collected {
            // The texts of `collect()` are put together, and a sum of no number is said.
            let term = if let Function::Collected(_, separator) = &columns[c].of {
                self.together_term(scratch.as_str(), separator.as_str(), at)
            } else {
                self.sum_shown(scratch.as_str(), at)
            };
            let column = stored(columns[c].name.as_str());
            let made = vec![(column, term)];
            proof! { set_c = made@; }
            let input = std::mem::replace(&mut flow.plan, Plan::named(""));
            let mapped = input.map(made);
            proof! { mapped_c = mapped.formal(); }
            let again = placed::plan(&self.s, mapped, at);
            proof! { again_c = again.formal(); }
            let gone = vec![stored(scratch.as_str())];
            proof! { gone_c = gone@; }
            let dropped = again.without(gone);
            proof! { dropped_c = dropped.formal(); }
            flow.plan = placed::plan(&self.s, dropped, at);
        }
        proof_decl! {
            let ghost placed_g = flow.plan.formal();
            let ghost set_g = set@;
            let ghost mut mapped_g = placed_g;
            let ghost mut again_g = placed_g;
            let ghost mut dropped_g = placed_g;
            let ghost mut gone_g: Seq<String> = Seq::empty();
        }
        if counts {
            let input = std::mem::replace(&mut flow.plan, Plan::named(""));
            let mapped = input.map(set);
            proof! { mapped_g = mapped.formal(); }
            let again = placed::plan(&self.s, mapped, at);
            proof! { again_g = again.formal(); }
            let gone = vec![stored(rows.as_str())];
            proof! { gone_g = gone@; }
            let dropped = again.without(gone);
            proof! { dropped_g = dropped.formal(); }
            flow.plan = placed::plan(&self.s, dropped, at);
        }
        self.closes(&flow.cols);
        let mut cols = grouped_columns();
        let mut i = 0;
        proof_decl! { let ghost to = typed(names, worths); }
        proof! { assert(to.take(0) =~= Seq::empty()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= columns@.len(),
                names == names_of(columns@),
                to == typed(names, worths),
                worths == worths_of(columns@),
                cols.layout() == sets_in(gathered(), to.take(i as int)),
                cols.kept().0 == Set::<Text>::empty(),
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
                assert(to.take(i + 1).drop_last() =~= to.take(i as int));
                assert(worths_of(columns@)[i as int] == worth_of(columns@[i as int]));
                assert(to.take(i + 1).last() == (names[i as int], number));
                reveal_with_fuel(sets_in, 2);
                assert(cols.kept().0 =~= Set::<Text>::empty());
            }
            i += 1;
        }
        flow.cols = cols;
        flow.aggregated = true;
        proof! {
            assert(to.take(columns@.len() as int) =~= to);
            let cols = columns_named(names);
            let said: Seq<Said> = worths.map_values(|w: Worth| said_by(w));
            let of_none = |e: Env| true;
            lemma_read_items(cols_g, items@, self.depth as nat, columns@);
            lemma_read_list(cols_g, items@, self.depth as nat);
            lemma_list_columns(
                readings(cols_g, items@, self.depth as nat),
                names,
                worths,
            );
            let of = readings(cols_g, items@, self.depth as nat);
            OnEmpty::Row.lemma_reads();
            lemma_picks_word::<OnEmpty>(OnEmpty::Row);
            assert forall|e: Env| #[trigger] picks::<OnEmpty>(on, e, on_none(of_none(e))) by {
                assert(picks::<OnEmpty>(on, e, OnEmpty::Row));
            }
            let t = flow.shape(query);
            assert(t.cols == sets_in(gathered(), typed(names, worths)));
            assert(flow.cols.kept().1 =~= Seq::empty());
            assert forall|g: crate::told::plans::Ground, row: opentide_semantics::value::Record|
                #[trigger] (t.also)(g, row) by {
                assert(flow.cols.kept().0 =~= Set::<Text>::empty());
            }
            let reading = stats_of(of);
            let behind = flow::behind(was.said@, alone(reading));
            if counts && collected is None {
                assert(!names.contains(rows@));
                assert forall|j: int| 0 <= j < names.len() && noughted(#[trigger] worths[j]) implies counted_at.contains(j) by {
                    assert(noughted(worth_of(columns@[j])));
                }
                assert forall|k: int| 0 <= k < counted_at.len() implies 0 <= #[trigger] counted_at[k] < names.len()
                    && noughted(worths[counted_at[k]]) by {
                    assert(noughted(worth_of(columns@[counted_at[k]])));
                }
                assert forall|k: int| 0 <= k < set_g.len() implies (#[trigger] set_g[k]).0@ == column_of(names[counted_at[k]])
                    && takes_noughts(set_g[k].1, column_of(names[counted_at[k]]), column_of(rows@)) by {
                    assert(0 <= counted_at[k] < names.len());
                }
                assert(gone_g.map_values(|one: String| one@) =~= seq![column_of(rows@)]);
                assert forall|k: int| 0 <= k < names.len() implies flow::folds::says_of(
                    plans,
                    s,
                    #[trigger] listed[k],
                    cols[k],
                    said[k],
                ) by {
                    assert(listed[k] == functions[k].formal());
                }
                lemma_counted_list_node(
                    node,
                    under,
                    listed,
                    on,
                    placed_g,
                    mapped_g,
                    again_g,
                    dropped_g,
                    set_g,
                    gone_g,
                    plans,
                    s,
                    was.said@,
                    t,
                    of,
                    names,
                    worths,
                    rows@,
                    counted_at,
                );
                lemma_as_flows(flow.plan.formal(), dropped_g, plans, t, behind);
            } else if let Some(c) = collected {
                let c = c as int;
                let under_names = names.update(c, scratch@);
                let under_said = said.update(c, grouped_said(columns@[c]));
                let under_cols = columns_named(under_names);
                let (_, separator) = super::collects::collected_parts(columns@[c].of);
                let field = names[c];
                assert(worths[c] == worth_of(columns@[c]));
                assert(names[c] == columns@[c].name@);
                assert(!names.contains(scratch@));
                assert(under_names.no_duplicates()) by {
                    assert forall|i: int, j: int|
                        0 <= i < under_names.len() && 0 <= j < under_names.len() && i != j
                            implies under_names[i] != under_names[j] by {
                        if i == c {
                            assert(names.contains(names[j]));
                        } else if j == c {
                            assert(names.contains(names[i]));
                        }
                    }
                }
                assert forall|i: int| 0 <= i < under_names.len() implies (#[trigger] under_names[i]).len() > 0 by {
                    if i != c {
                        assert(names[i].len() > 0);
                    }
                }
                assert forall|k: int| 0 <= k < names.len() implies flow::folds::says_of(
                    plans,
                    s,
                    #[trigger] listed[k],
                    under_cols[k],
                    under_said[k],
                ) by {
                    assert(listed[k] == functions[k].formal());
                    assert(under_cols[k] == column_of(under_names[k]));
                    assert(under_names[k] == grouped_as(columns@[k], scratch@));
                    if k == c {
                        super::collects_all::lemma_of_from_in(
                            plans,
                            s,
                            listed[k],
                            under_cols[k],
                            under_said[k],
                        );
                    } else {
                        assert(!scratched(columns@[k].of));
                        assert(under_said[k] == said_by(worth_of(columns@[k])));
                    }
                }
                if counts {
                    let all = names.push(rows@);
                    let under_all = under_names.push(rows@);
                    let said_all = under_said.push(says_all());
                    let under_columns = columns_named(under_all);
                    assert(under_columns =~= under_cols.push(column_of(rows@)));
                    assert(!names.contains(rows@));
                    assert(rows@ != scratch@);
                    assert(under_all.update(c, field) =~= all);
                    assert(under_all.no_duplicates()) by {
                        assert forall|i: int, j: int|
                            0 <= i < under_all.len() && 0 <= j < under_all.len() && i != j
                                implies under_all[i] != under_all[j] by {
                            if i < names.len() && j < names.len() {
                                assert(under_names[i] != under_names[j]);
                            } else if i < names.len() {
                                assert(i == c || names.contains(under_all[i]));
                            } else {
                                assert(j == c || names.contains(under_all[j]));
                            }
                        }
                    }
                    assert(all.no_duplicates()) by {
                        assert forall|i: int, j: int|
                            0 <= i < all.len() && 0 <= j < all.len() && i != j implies all[i]
                            != all[j] by {
                            if i < names.len() && j < names.len() {
                                assert(names[i] != names[j]);
                            } else if i < names.len() {
                                assert(names.contains(all[i]));
                            } else {
                                assert(names.contains(all[j]));
                            }
                        }
                    }
                    assert(!all.contains(scratch@)) by {
                        assert forall|i: int| 0 <= i < all.len() implies all[i] != scratch@ by {
                            if i < names.len() {
                                assert(names.contains(all[i]));
                            }
                        }
                    }
                    assert forall|k: int| 0 <= k < listed.len() implies flow::folds::says_of(
                        plans,
                        s,
                        #[trigger] listed[k],
                        under_columns[k],
                        said_all[k],
                    ) by {
                        if k < names.len() {
                            assert(under_columns[k] == under_cols[k] && said_all[k] == under_said[k]);
                        }
                    }
                    lemma_list_node_folded(node, under, listed, on, plans, s, was.said@, under_all, said_all);
                    let first = super::collects_all::counted_said(names, rows@, worths);
                    assert(gone_c.map_values(|one: String| one@) =~= seq![column_of(scratch@)]);
                    if columns@[c].of is Sum {
                        super::sums::lemma_summed_for_counted(
                            names,
                            under_all,
                            said_all,
                            rows@,
                            worths,
                            c,
                            scratch@,
                            worths[c]->Sum_0,
                        );
                        super::collects_all::lemma_collected_folded(
                            node,
                            grouped_g,
                            mapped_c,
                            again_c,
                            dropped_c,
                            set_c,
                            gone_c,
                            plans,
                            s,
                            was.said@,
                            |e: Env| true,
                            first,
                            under_all,
                            said_all,
                            c,
                            scratch@,
                            field,
                            |e: Env, v: Value| summed_shown(e, v),
                            |v: Value| super::sums::fine(v),
                        );
                    } else {
                        assert(columns@[c].of is Collected);
                        assert(names[c] == super::collects::collected_parts(columns@[c].of).0);
                    super::collects_all::lemma_joined_for_counted(
                        names,
                        under_all,
                        said_all,
                        rows@,
                        worths,
                        c,
                        scratch@,
                        field,
                        separator,
                        COLLECTED_MOST as nat,
                    );
                    super::collects_all::lemma_collected_folded(
                        node,
                        grouped_g,
                        mapped_c,
                        again_c,
                        dropped_c,
                        set_c,
                        gone_c,
                        plans,
                        s,
                        was.said@,
                        |e: Env| true,
                        first,
                        under_all,
                        said_all,
                        c,
                        scratch@,
                        field,
                        |e: Env, v: Value| put_together(v, separator),
                        |v: Value| true,
                    );
                    }
                    assert forall|j: int| 0 <= j < names.len() && noughted(#[trigger] worths[j]) implies counted_at.contains(j) by {
                        assert(noughted(worth_of(columns@[j])));
                    }
                    assert forall|k: int| 0 <= k < counted_at.len() implies 0 <= #[trigger] counted_at[k] < names.len()
                        && noughted(worths[counted_at[k]]) by {
                        assert(noughted(worth_of(columns@[counted_at[k]])));
                    }
                    assert forall|k: int| 0 <= k < set_g.len() implies (#[trigger] set_g[k]).0@ == column_of(names[counted_at[k]])
                        && takes_noughts(set_g[k].1, column_of(names[counted_at[k]]), column_of(rows@)) by {
                        assert(0 <= counted_at[k] < names.len());
                    }
                    assert(gone_g.map_values(|one: String| one@) =~= seq![column_of(rows@)]);
                    flow::folds_noughts::lemma_counted_list_flows(
                        dropped_c,
                        placed_g,
                        mapped_g,
                        again_g,
                        dropped_g,
                        set_g,
                        gone_g,
                        plans,
                        s,
                        was.said@,
                        t,
                        of,
                        names,
                        worths,
                        rows@,
                        counted_at,
                        first,
                    );
                    lemma_as_flows(flow.plan.formal(), dropped_g, plans, t, behind);
                } else {
                assert(columns@[c].of is Collected) by {
                    assert(!noughted(worth_of(columns@[c])));
                }
                assert(field == super::collects::collected_parts(columns@[c].of).0);
                lemma_list_node_folded(node, under, listed, on, plans, s, was.said@, under_names, under_said);
                assert forall|i: int| 0 <= i < names.len() && i != c implies !((#[trigger] worths[i]) is Count) by {
                    assert(!(columns@[i].of is Count));
                }
                assert forall|i: int| 0 <= i < names.len() && i != c implies #[trigger] under_said[i] == said_by(worths[i]) by {
                    assert(said[i] == said_by(worths[i]));
                }
                assert(gone_c.map_values(|one: String| one@) =~= seq![column_of(scratch@)]);
                super::collects_all::lemma_collected_list_flows(
                    node,
                    grouped_g,
                    mapped_c,
                    again_c,
                    dropped_c,
                    set_c,
                    gone_c,
                    plans,
                    s,
                    was.said@,
                    t,
                    of,
                    names,
                    under_names,
                    under_said,
                    worths,
                    c,
                    scratch@,
                    field,
                    separator,
                    COLLECTED_MOST as nat,
                );
                lemma_as_flows(flow.plan.formal(), dropped_c, plans, t, behind);
                }
            } else {
                assert forall|k: int| 0 <= k < listed.len() implies flow::folds::says_of(
                    plans,
                    s,
                    #[trigger] listed[k],
                    cols[k],
                    said[k],
                ) by {
                    assert(listed[k] == functions[k].formal());
                }
                assert forall|i: int| 0 <= i < worths.len() implies !noughted(#[trigger] worths[i]) by {
                    assert(!noughted(worth_of(columns@[i])));
                }
                lemma_extreme_list_node(node, under, listed, on, plans, s, was.said@, t, of, names, worths);
                lemma_as_flows(flow.plan.formal(), node, plans, t, behind);
            }
            flow.said@ = behind;
            lemma_behind_closed(was.said@, alone(reading));
            assert(flow.told(query, plans));
            lemma_list_layout(names, typed(names, worths));
            assert(staged(*flow));
        }
        true
    }

    /// A list of one `count()`, `sum()`, `max()`, `min()`, `avg()`, `collect()` or
    /// `selectLast()` as that function alone:
    /// the plan is the function's, which leaves a row or none of no event open, and "of one
    /// function" `stats()` may give that function's rows. Where the list is another, the flow
    /// is as it was.
    #[verus_spec(r =>
        requires
            old(flow).told(old(self).query@, old(self).plans()),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            r ==> final(flow).told(final(self).query@, final(self).plans()) && staged(*final(flow)) && (
            list_reading(old(flow).cols.layout(), functions@, old(self).depth as nat) matches Some(reading)
                && final(flow).may() == flow::behind(old(flow).may(), alone(reading))),
            !r ==> *final(flow) == *old(flow),
    )]
    fn one_function_step(&mut self, functions: &[Arg], flow: &mut Flow, at: ByteSpan) -> bool {
        if functions.len() != 1 || self.depth >= DEPTH - 1 {
            return false;
        }
        let Given::Expr(x) = &functions[0].is else {
            return false;
        };
        let Kind::Call(call) = &x.is else {
            return false;
        };
        if call.negated {
            return false;
        }
        proof_decl! {
            let ghost (query, depth, layout) = (self.query@, self.depth as nat, flow.cols.layout());
            let ghost was = flow.may();
        }
        proof! {
            reveal_strlit("count");
            reveal_strlit("sum");
            reveal_strlit("collect");
            reveal_strlit("selectLast");
        }
        let before = flow.cols.clone();
        proof_decl! { let ghost mut read: Option<Reading> = None; }
        let greatest = call.name.as_str() == "max";
        let mean = call.name.as_str() == "avg";
        if greatest || mean || call.name.as_str() == "min" {
            let kind = if mean { None } else { Some(greatest) };
            if !self.number_step(call, flow, at, kind) {
                return false;
            }
            self.closes(&before);
            proof! {
                reveal_strlit("avg");
                reveal_strlit("min");
                reveal_strlit("max");
                assert(call.name@ == if mean { "avg"@ } else if greatest { "max"@ } else { "min"@ });
                assert("avg"@[0] == 'a' && "sum"@[0] == 's' && "min"@[0] == 'm' && "max"@[0] == 'm');
                assert("min"@[1] == 'i' && "max"@[1] == 'a' && "count"@.len() == 5);
                let (field_kind, left_out) = (number_kind(kind), number_name(kind));
                reveal_with_fuel(called_reading, 2);
                assert(one_field_of(call.name@) == Some((field_kind, left_out)));
                read = one_field_read(field_kind, left_out, args_of(*call), call.stray);
            }
        } else if call.name.as_str() == "count" {
            if !(self.count_step(call, flow, at) || self.distinct_step(call, flow, at)) {
                return false;
            }
            // The rows from here on have columns of their own.
            self.closes(&before);
            proof! {
                read = count_reading(*call);
                reveal_with_fuel(called_reading, 2);
            }
        } else if call.name.as_str() == "selectLast" {
            if !self.latest_step(call, flow, at) {
                return false;
            }
            self.closes(&before);
            proof! {
                read = select_last_read(args_of(*call), call.stray);
                lemma_select_last_called(layout, *call, depth + 1);
            }
        } else if call.name.as_str() == "sum" {
            if !self.sum_step(call, flow, at) {
                return false;
            }
            proof! {
                read = one_field_read(OneField::Sum, aggregates::sum_as(), args_of(*call), call.stray);
                assert("count"@.len() == 5);
                reveal_with_fuel(called_reading, 2);
                assert(one_field_of(call.name@) == Some((OneField::Sum, aggregates::sum_as())));
            }
        } else if call.name.as_str() == "collect" {
            if !self.collect_step(call, flow, at) {
                return false;
            }
            proof! {
                read = collect_read(args_of(*call), call.stray);
                reveal_with_fuel(called_reading, 2);
            }
        } else {
            return false;
        }
        proof! {
            let reading = read->Some_0;
            assert(called_reading(layout, call.name@, args_of(*call), call.stray, depth + 1) == read);
            lemma_one_listed(layout, functions@, depth, reading);
            let outer = list_reading(layout, functions@, depth)->0;
            lemma_one_wider(was, reading, outer);
            let more = flow::behind(was, alone(outer));
            lemma_weaker(flow.plan.formal(), self.plans(), flow.shape(query), flow.said@, more);
            flow.said@ = more;
            lemma_behind_closed(was, alone(outer));
        }
        true
    }

    /// `[f(), g()]` as a stage: the lists that a step here proves, and whatever else is one
    /// that `stats_entry` has until its proof.
    #[verus_spec(
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (stats_means(old(self).query@, old(flow).cols.layout(), functions@, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] flow::behind(old(flow).may(), s),
    )]
    pub(in crate::cql) fn list_entry(&mut self, functions: &[Arg], flow: &mut Flow, at: ByteSpan) {
        proof_decl! {
            let ghost (query, depth, layout) = (self.query@, self.depth as nat, flow.cols.layout());
            let ghost was = flow.may();
        }
        if self.one_function_step(functions, flow, at) || self.list_step(functions, flow, at) {
            proof! {
                let reading = list_reading(layout, functions@, depth)->0;
                let s = alone(reading);
                assert(stats_means(query, layout, functions@, depth, s, flow.cols.layout()));
                assert(flow.may() == flow::behind(was, s));
                assert(has_all(self.plans(), self.plans()));
            }
            return;
        }
        self.stats_entry(functions, flow, at);
    }

    /// `stats([f(), g()])`, where its list is one that is proved here.
    #[verus_spec(r =>
        requires
            old(flow).told(old(self).query@, old(self).plans()),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            r ==> final(flow).told(final(self).query@, final(self).plans()) && staged(*final(flow)) && (exists|s: Stage|
                aggregate_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout())
                    && final(flow).may() == #[trigger] flow::behind(old(flow).may(), s)),
            !r ==> *final(flow) == *old(flow),
    )]
    pub(in crate::cql) fn stats_list_step(&mut self, call: &Call, flow: &mut Flow) -> bool {
        proof_decl! {
            let ghost (query, depth, layout) = (self.query@, self.depth as nat, flow.cols.layout());
            let ghost was = flow.may();
        }
        proof! { reveal_strlit("function"); }
        let parameters = ["function"];
        if call.name.as_str() != "stats" || call.stray || !each_once(call, &parameters) {
            return false;
        }
        proof! { assert(parameters@.map_values(|one: &str| one@) =~= seq!["function"@]); }
        let Some(function) = given(call, "function") else {
            return false;
        };
        let Some(items) = items_in(function) else {
            return false;
        };
        if !(self.one_function_step(items.as_slice(), flow, call.at)
            || self.list_step(items.as_slice(), flow, call.at))
        {
            return false;
        }
        proof! {
            lemma_called_stats(layout, args_of(*call), depth, *function);
            reveal_strlit("stats");
            reveal_strlit("appendAggregation");
            assert(call.name@ != "appendAggregation"@);
            let reading = list_reading(layout, items@, depth)->0;
            let s = alone(reading);
            assert(aggregate_means(query, layout, *call, depth, s, flow.cols.layout()));
            assert(flow.may() == flow::behind(was, s));
        }
        true
    }
}

verus! {

/// A list of one call is read as that call's reading in a list of its own.
proof fn lemma_one_listed(cols: Layout, items: Seq<Arg>, depth: nat, reading: Reading)
    requires
        depth + 1 < DEPTH,
        items.len() == 1,
        items[0].is matches Given::Expr(x) && x.is matches Kind::Call(c) && !c.negated
            && called_reading(cols, c.name@, args_of(c), c.stray, depth + 1) == Some(reading),
    ensures
        list_reading(cols, items, depth) matches Some(outer) && outer == stats_of(seq![reading]),
{
    assert(item_reading(cols, items[0], depth) == Some(reading)) by {
        reveal_with_fuel(item_reading, 2);
    }
    lemma_read_list(cols, items, depth);
    assert(readings(cols, items, depth) =~= seq![reading]);
}

/// "Of one function", `stats()` gives that function's rows.
proof fn lemma_one_wider(was: flow::May, reading: Reading, outer: Reading)
    requires
        outer == stats_of(seq![reading]),
    ensures
        forall|g: Ground, a: Events| #[trigger]
            flow::behind(was, alone(reading))(g, a) ==> flow::behind(was, alone(outer))(g, a),
{
    assert forall|q: Asked, before: Events, after: Events| #[trigger]
        (reading.gives)(q, before, after) implies (outer.gives)(q, before, after) by {
        reveal(stats_of);
        reveal(aggregates::stats);
        let functions = functions_of(q, seq![reading]);
        assert(functions.len() == 1 && functions[0] == as_function(q, reading));
        assert(aggregates::gives(functions[0], before, after));
    }
    assert forall|g: Ground, a: Events| #[trigger]
        flow::behind(was, alone(reading))(g, a) implies flow::behind(was, alone(outer))(g, a) by {
        let (before, made) = choose|before: Events, made: Events| #[trigger]
            was(g, before) && #[trigger] alone(reading)(g, before, made) && all_alike(made, a);
        let read = choose|read: Events| #[trigger]
            in_any_order(before, read) && (reading.gives)(rows_asked(g), read, made);
        assert(alone(outer)(g, before, made));
    }
}

/// The row of functions that give the least or the greatest is as the module makes it: what
/// they give of no event is no value already.
proof fn lemma_extremes_shown(
    worths: Seq<Worth>,
    columns: Seq<Text>,
    e: Env,
    read: crate::cql::stages::Events,
    row: opentide_semantics::value::Record,
)
    requires
        worths.len() == columns.len(),
        forall|i: int| 0 <= i < worths.len() ==> !noughted(#[trigger] worths[i]),
        exists|values: Seq<opentide_semantics::value::Value>|
            #![trigger flow::folds::row_of(columns, values)]
            values.len() == columns.len() && row == flow::folds::row_of(columns, values) && forall|
                k: int,
            |
                0 <= k < columns.len() ==> said_by(#[trigger] worths[k])(e, read, values[k]),
    ensures
        exists|values: Seq<opentide_semantics::value::Value>|
            #![trigger shown_all(e, read, values)]
            values.len() == columns.len() && row == flow::folds::row_of(
                columns,
                shown_all(e, read, values),
            ) && forall|i: int|
                0 <= i < columns.len() ==> said_by(#[trigger] worths[i])(e, read, values[i]),
{
    let values = choose|values: Seq<opentide_semantics::value::Value>|
        #![trigger flow::folds::row_of(columns, values)]
        values.len() == columns.len() && row == flow::folds::row_of(columns, values) && forall|
            k: int,
        |
            0 <= k < columns.len() ==> said_by(#[trigger] worths[k])(e, read, values[k]);
    assert(shown_all(e, read, values) =~= values) by {
        assert forall|i: int| 0 <= i < values.len() implies #[trigger] shown_all(e, read, values)[i]
            == values[i] by {
            assert(said_by(worths[i])(e, read, values[i]));
            if read.len() == 0 {
                lemma_shown_of_none(worths[i], e, read, values[i]);
            }
        }
    }
}

/// A `group` of all rows with these aggregates has one row with what each says.
proof fn lemma_list_node_folded(
    node: formal::Json,
    under: formal::Json,
    listed: Seq<formal::Json>,
    on: formal::Json,
    plans: crate::told::plans::Names,
    s: flow::Shape,
    may: flow::May,
    names: Seq<Text>,
    said: Seq<Said>,
)
    requires
        crate::made::nodes::is_node(
            node,
            "group"@,
            seq![
                ("input"@, under),
                ("keys"@, formal::Json::List(Seq::empty())),
                ("aggs"@, formal::Json::List(listed)),
                ("on_empty"@, on),
            ],
        ),
        flow::flows(under, plans, s, may),
        names.len() == listed.len(),
        said.len() == listed.len(),
        forall|k: int|
            0 <= k < listed.len() ==> flow::folds::says_of(
                plans,
                s,
                #[trigger] listed[k],
                columns_named(names)[k],
                said[k],
            ),
        forall|e: Env| #[trigger] picks::<OnEmpty>(on, e, on_none(true)),
    ensures
        flow::folds::folded(
            node,
            plans,
            s,
            may,
            |e: Env| true,
            grouped_row(columns_named(names), said),
        ),
{
    lemma_group_folds(
        node,
        under,
        plans,
        s,
        may,
        listed,
        on,
        |e: Env| true,
        columns_named(names),
        said,
    );
}

/// A `group` whose one row has the least or the greatest of each function is a flow of
/// `stats()` of them.
proof fn lemma_extreme_list_flows(
    node: formal::Json,
    plans: crate::told::plans::Names,
    s: flow::Shape,
    may: flow::May,
    t: flow::Shape,
    of: Seq<Reading>,
    names: Seq<Text>,
    worths: Seq<Worth>,
)
    requires
        flow::folds::folded(
            node,
            plans,
            s,
            may,
            |e: Env| true,
            grouped_row(columns_named(names), worths.map_values(|w: Worth| said_by(w))),
        ),
        own_names(names),
        all_read_as(of, names, worths),
        forall|i: int| 0 <= i < worths.len() ==> !noughted(#[trigger] worths[i]),
        t.cols == sets_in(gathered(), typed(names, worths)),
        t.by == flow::ways::by_keys(Seq::empty(), false),
        forall|g: crate::told::plans::Ground, row: opentide_semantics::value::Record| #[trigger]
            (t.also)(g, row),
    ensures
        flow::flows(node, plans, t, flow::behind(may, alone(stats_of(of)))),
{
    let cols = columns_named(names);
    let said: Seq<Said> = worths.map_values(|w: Worth| said_by(w));
    let holds = grouped_row(cols, said);
    let of_none = |e: Env| true;
    assert forall|
        g: crate::told::plans::Ground,
        read: crate::cql::stages::Events,
        row: opentide_semantics::value::Record,
    |
        #![trigger holds(g, read, row)]
        holds(g, read, row) implies exists|values: Seq<opentide_semantics::value::Value>|
        #![trigger shown_all(g.env, read, values)]
        values.len() == names.len() && stands(names, shown_all(g.env, read, values), row) && forall|
            i: int,
        |
            0 <= i < names.len() ==> said_by(#[trigger] worths[i])(g.env, read, values[i]) by {
        let values = choose|values: Seq<opentide_semantics::value::Value>|
            #![trigger flow::folds::row_of(cols, values)]
            values.len() == cols.len() && row == flow::folds::row_of(cols, values) && forall|k: int|

                0 <= k < cols.len() ==> (#[trigger] said[k])(g.env, read, values[k]);
        assert forall|k: int| 0 <= k < cols.len() implies said_by(#[trigger] worths[k])(
            g.env,
            read,
            values[k],
        ) by {
            assert(said[k] == said_by(worths[k]));
        }
        lemma_extremes_shown(worths, cols, g.env, read, row);
        let shown = choose|shown: Seq<opentide_semantics::value::Value>|
            #![trigger shown_all(g.env, read, shown)]
            shown.len() == cols.len() && row == flow::folds::row_of(
                cols,
                shown_all(g.env, read, shown),
            ) && forall|i: int|
                0 <= i < cols.len() ==> said_by(#[trigger] worths[i])(g.env, read, shown[i]);
        lemma_in_list_row(names, shown_all(g.env, read, shown));
        assert(stands(names, shown_all(g.env, read, shown), row));
    }
    lemma_list_flows(node, plans, s, may, of_none, holds, t, of, names, worths);
}

/// A list with no count: its `group` is a flow of `stats()` of its functions.
proof fn lemma_extreme_list_node(
    node: formal::Json,
    under: formal::Json,
    listed: Seq<formal::Json>,
    on: formal::Json,
    plans: crate::told::plans::Names,
    s: flow::Shape,
    may: flow::May,
    t: flow::Shape,
    of: Seq<Reading>,
    names: Seq<Text>,
    worths: Seq<Worth>,
)
    requires
        crate::made::nodes::is_node(
            node,
            "group"@,
            seq![
                ("input"@, under),
                ("keys"@, formal::Json::List(Seq::empty())),
                ("aggs"@, formal::Json::List(listed)),
                ("on_empty"@, on),
            ],
        ),
        flow::flows(under, plans, s, may),
        listed.len() == names.len(),
        worths.len() == names.len(),
        forall|k: int|
            0 <= k < names.len() ==> flow::folds::says_of(
                plans,
                s,
                #[trigger] listed[k],
                columns_named(names)[k],
                worths.map_values(|w: Worth| said_by(w))[k],
            ),
        forall|e: Env| #[trigger] picks::<OnEmpty>(on, e, on_none(true)),
        own_names(names),
        all_read_as(of, names, worths),
        forall|i: int| 0 <= i < worths.len() ==> !noughted(#[trigger] worths[i]),
        t.cols == sets_in(gathered(), typed(names, worths)),
        t.by == flow::ways::by_keys(Seq::empty(), false),
        forall|g: crate::told::plans::Ground, row: opentide_semantics::value::Record| #[trigger]
            (t.also)(g, row),
    ensures
        flow::flows(node, plans, t, flow::behind(may, alone(stats_of(of)))),
{
    hide(stats_of);
    let cols = columns_named(names);
    let said: Seq<Said> = worths.map_values(|w: Worth| said_by(w));
    lemma_group_folds(node, under, plans, s, may, listed, on, |e: Env| true, cols, said);
    lemma_extreme_list_flows(node, plans, s, may, t, of, names, worths);
}

/// A list with a count: its `group`, which also counts all rows, and the two `map`s over it
/// are a flow of `stats()` of the functions.
proof fn lemma_counted_list_node(
    node: formal::Json,
    under: formal::Json,
    listed: Seq<formal::Json>,
    on: formal::Json,
    placed: formal::Json,
    mapped: formal::Json,
    again: formal::Json,
    dropped: formal::Json,
    set: Seq<(String, Term)>,
    drop: Seq<String>,
    plans: crate::told::plans::Names,
    s: flow::Shape,
    may: flow::May,
    t: flow::Shape,
    of: Seq<Reading>,
    names: Seq<Text>,
    worths: Seq<Worth>,
    rows: Text,
    at: Seq<int>,
)
    requires
        crate::made::nodes::is_node(
            node,
            "group"@,
            seq![
                ("input"@, under),
                ("keys"@, formal::Json::List(Seq::empty())),
                ("aggs"@, formal::Json::List(listed)),
                ("on_empty"@, on),
            ],
        ),
        flow::flows(under, plans, s, may),
        listed.len() == names.len() + 1,
        worths.len() == names.len(),
        forall|k: int|
            0 <= k < names.len() ==> flow::folds::says_of(
                plans,
                s,
                #[trigger] listed[k],
                columns_named(names)[k],
                worths.map_values(|w: Worth| said_by(w))[k],
            ),
        flow::folds::says_of(plans, s, listed[names.len() as int], column_of(rows), says_all()),
        forall|e: Env| #[trigger] picks::<OnEmpty>(on, e, on_none(true)),
        forall|p: means::Plan| #[trigger]
            crate::made::says_plan(placed, p) ==> crate::made::says_plan(node, p),
        crate::made::nodes::is_node(
            mapped,
            "map"@,
            seq![("input"@, placed), ("set"@, crate::made::each_pair(set))],
        ),
        forall|p: means::Plan| #[trigger]
            crate::made::says_plan(again, p) ==> crate::made::says_plan(mapped, p),
        crate::made::nodes::is_node(
            dropped,
            "map"@,
            seq![
                ("input"@, again),
                ("set"@, crate::made::each_pair(Seq::<(String, Term)>::empty())),
                ("drop"@, crate::made::each(drop)),
            ],
        ),
        drop.map_values(|one: String| one@) == seq![column_of(rows)],
        own_names(names),
        !names.contains(rows),
        rows.len() > 0,
        all_read_as(of, names, worths),
        set.len() == at.len(),
        at.no_duplicates(),
        forall|k: int|
            0 <= k < at.len() ==> 0 <= #[trigger] at[k] < names.len() && noughted(worths[at[k]]),
        forall|i: int| 0 <= i < names.len() && noughted(#[trigger] worths[i]) ==> at.contains(i),
        forall|k: int|
            0 <= k < at.len() ==> (#[trigger] set[k]).0@ == column_of(names[at[k]])
                && takes_noughts(set[k].1, column_of(names[at[k]]), column_of(rows)),
        t.cols == sets_in(gathered(), typed(names, worths)),
        t.by == flow::ways::by_keys(Seq::empty(), false),
        forall|g: crate::told::plans::Ground, row: opentide_semantics::value::Record| #[trigger]
            (t.also)(g, row),
    ensures
        flow::flows(dropped, plans, t, flow::behind(may, alone(stats_of(of)))),
{
    hide(stats_of);
    let all = names.push(rows);
    let columns = columns_named(all);
    let cols = columns_named(names);
    let said: Seq<Said> = worths.map_values(|w: Worth| said_by(w));
    let said_all = said.push(says_all());
    assert(columns =~= cols.push(column_of(rows)));
    assert(own_names(all)) by {
        assert forall|a: int, b: int|
            0 <= a < all.len() && 0 <= b < all.len() && a != b implies all[a] != all[b] by {
            if a < names.len() && b < names.len() {
                assert(names[a] != names[b]);
            } else if a < names.len() {
                assert(names.contains(names[a]));
            } else {
                assert(names.contains(names[b]));
            }
        }
    }
    assert forall|k: int| 0 <= k < listed.len() implies flow::folds::says_of(
        plans,
        s,
        #[trigger] listed[k],
        columns[k],
        said_all[k],
    ) by {
        if k < names.len() {
            assert(columns[k] == cols[k] && said_all[k] == said[k]);
        }
    }
    lemma_group_folds(node, under, plans, s, may, listed, on, |e: Env| true, columns, said_all);
    let first = grouped_row(columns, said_all);
    assert forall|
        g: crate::told::plans::Ground,
        read: crate::cql::stages::Events,
        row: opentide_semantics::value::Record,
    |
        #![trigger first(g, read, row)]
        first(g, read, row) implies exists|mine: Seq<opentide_semantics::value::Value>| #[trigger]
        flow::folds_noughts::of_grouped(names, rows, worths, g, read, row, mine) by {
        flow::folds_noughts::lemma_counted_row(names, rows, worths, g, read, row);
    }
    lemma_counted_list_flows(
        node,
        placed,
        mapped,
        again,
        dropped,
        set,
        drop,
        plans,
        s,
        may,
        t,
        of,
        names,
        worths,
        rows,
        at,
        first,
    );
}

/// The node of a `group` of all rows with the aggregates of a list.
pub(super) proof fn lemma_list_node(
    node: formal::Json,
    under: formal::Json,
    aggs: Seq<formal::Json>,
    on: formal::Json,
)
    requires
        ({
            let pairs = crate::made::each_pair(Seq::<(String, crate::form::Term)>::empty());
            crate::made::nodes::is_node(
                node,
                "group"@,
                seq![("input"@, under), ("keys"@, pairs)] + Seq::empty() + seq![
                    ("aggs"@, formal::Json::List(aggs)),
                ] + seq![("on_empty"@, on)],
            )
        }),
    ensures
        crate::made::nodes::is_node(
            node,
            "group"@,
            seq![
                ("input"@, under),
                ("keys"@, formal::Json::List(Seq::empty())),
                ("aggs"@, formal::Json::List(aggs)),
                ("on_empty"@, on),
            ],
        ),
{
    let pairs = crate::made::each_pair(Seq::<(String, crate::form::Term)>::empty());
    assert(pairs->List_0 =~= Seq::empty());
    assert(seq![("input"@, under), ("keys"@, pairs)] + Seq::empty() + seq![
        ("aggs"@, formal::Json::List(aggs)),
    ] + seq![("on_empty"@, on)] =~= seq![
        ("input"@, under),
        ("keys"@, formal::Json::List(Seq::empty())),
        ("aggs"@, formal::Json::List(aggs)),
        ("on_empty"@, on),
    ]);
}

} // verus!

verus! {

/// What the term of [`Lowerer::nought`] gives, of the parts it is read as.
proof fn lemma_nought_taken(
    w: World,
    here: Scope,
    ps: Seq<(means::Predicate, means::Term)>,
    other: Option<Box<means::Term>>,
    counted: Term,
    zero: Term,
    missing: Term,
    c: Text,
    n: Text,
)
    requires
        ps.len() == 1,
        holds(here.row, n),
        value_at(here.row, n) is Int,
        holds(here.row, c),
        one(value_at(here.row, c)) == value_at(here.row, c),
        forall|y: means::Term| #[trigger]
            says_term(counted.formal(), y) ==> y == means::Term::Field(n, None),
        worth(w, zero, here, Value::Int(0)),
        crate::told::tests(ps[0].0, counted, Op::Eq(None), seq![zero]),
        other matches Some(x) && *x == means::Term::Field(c, None),
        ps[0].1 matches means::Term::Open(of) && of.id == "cql:empty_aggregate"@ && (
        of.candidates matches Some(xs) && xs.len() == 2 && xs[0] == means::Term::Field(c, None)
            && says_term(missing.formal(), xs[1])),
        forall|x: means::Term| #[trigger]
            says_term(missing.formal(), x) ==> (x matches means::Term::Const(v)
                && crate::made::constant_says(Constant::Missing.says(), v)),
    ensures
        crate::told::gives(
            w,
            means::Term::Choose(ps, other),
            here,
            nought_of(w.env, here.row, c, n),
        ),
{
    let count = value_at(here.row, n)->Int_0;
    let is_none = count == 0;
    let held = value_at(here.row, c);
    let shown = nought_of(w.env, here.row, c, n);
    reveal(opentide_semantics::value::column);
    assert(opentide_semantics::value::column(Value::Map(here.row), n) == Value::Int(count));
    assert(opentide_semantics::value::column(Value::Map(here.row), c) == held);
    assert forall|y: means::Term| #[trigger]
        says_term(counted.formal(), y) implies crate::told::gives(
        w,
        y,
        here,
        Value::Int(count),
    ) by {
        reveal_with_fuel(one, 2);
        crate::told::lemma_plain_gives(w, y, here, Value::Int(count));
    }
    assert(worth(w, counted, here, Value::Int(count)));
    crate::told::lemma_tests_tell(
        w,
        ps[0].0,
        counted,
        Op::Eq(None),
        seq![zero],
        here,
        Value::Int(count),
        seq![Value::Int(0)],
    );
    let test = ps[0].0->Test_0;
    let case = opentide_semantics::env::taken(w.env, test.case);
    lemma_counts_none(w.env, w.module.tokenizers, test.op, case, count);
    assert(crate::told::tells(w, ps[0].0, here, is_none));
    if is_none {
        let open = ps[0].1->Open_0;
        let of = open.candidates->0;
        if second(w.env, open.id) {
            crate::told::lemma_constant_worth(w, Constant::Missing, missing, here);
            assert(crate::told::gives(w, of[1], here, Value::Missing));
        } else {
            crate::told::lemma_plain_gives(w, of[0], here, held);
        }
        crate::told::fields::lemma_open_term_taken(w, open, here, shown);
        crate::told::algebra::lemma_choose_gives(w, ps, other, here, 0, seq![is_none], shown);
    } else {
        crate::told::lemma_plain_gives(w, *other->0, here, held);
        crate::told::algebra::lemma_choose_gives(w, ps, other, here, 1, seq![is_none], shown);
    }
}

/// A whole number is one of nought exactly when it is nought.
proof fn lemma_counts_none(
    e: Env,
    own: Map<Text, Text>,
    op: means::Op,
    case: opentide_semantics::words::Case,
    count: int,
)
    requires
        op is Eq,
    ensures
        crate::told::one_meets(e, own, op, case, Value::Int(count), seq![Value::Int(0)]) == (count
            == 0),
{
    reveal_with_fuel(one, 2);
    let of = opentide_semantics::value::listed(one(Value::Int(count)));
    let zeros = seq![Value::Int(0)];
    assert(of =~= seq![Value::Int(count)]);
    let said = crate::told::plain(op, case);
    let p: int = opentide_semantics::value::two_to(1074) as int;
    opentide_semantics::algebra::values::lemma_two_to(1074, 1074);
    assert((count * p == 0) == (count == 0)) by (nonlinear_arith)
        requires
            p >= 1,
    ;
    assert(opentide_semantics::value::key(Value::Int(count))
        == opentide_semantics::value::Key::Number(count * p));
    assert(0 * p == 0) by (nonlinear_arith);
    assert(opentide_semantics::value::key(Value::Int(0)) == opentide_semantics::value::Key::Number(
        0 * p,
    ));
    assert(opentide_semantics::test::conversion(said.op, None) is None);
    assert(opentide_semantics::env::taken_if(e, said.convert) is None);
    assert(opentide_semantics::test::folded(case, Value::Int(count)) == Value::Int(count));
    assert(opentide_semantics::test::folded(case, Value::Int(0)) == Value::Int(0));
    let t = opentide_semantics::test::compare(e, own, said, of[0], zeros[0]);
    assert(t is True == (count == 0));
    if count == 0 {
        assert(crate::told::one_meets(e, own, op, case, Value::Int(count), zeros));
    }
}

} // verus!
