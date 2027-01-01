//! `tstats` at the start of a search: the events of a source in its window that its terms hold of,
//! in groups.
//!
//! What is proved ([`tallied_so`]): the table of a `tstats` gives rows that the written meaning
//! (`statistics::tstats_command`) allows, for a run within what its window, its terms and its
//! aggregates are proved for ([`tally_ready`]). The groups are those that `stats` is proved of.
//! With `summariesonly=t` the events are some of those, which the host alone says.
//!
//! Left out of what is said, by name ([`told_tstats`]): a macro among its parts, outside its
//! `where`; a `from` that is
//! no model, and a model whose name has a `*` or a `-`, or is empty; an
//! empty `fillnull_value`, and one beside an aggregate of a key; `prestats` and `append`; a subsearch among its terms; an aggregate that `stats` is not
//! proved of, that `tstats` does not have, or that is said twice.
//!
//! With `by _time` and a `span` the groups are those of the events by the start of the span that each
//! one's time is in ([`spanned_so`], for a run that [`spans_ready`] has). Left out of that, by name
//! ([`told_spans`]): a span of several days or of months, one in `log` units or `auto`, which
//! `binned::told_span` does not have; `_time` without a span; the key `_indextime`; a
//! `fillnull_value` beside it; an aggregate of a key, `_time` among them; and `earliest` and `latest`.
#[cfg(verus_keep_ghost)]
use opentide_semantics::algebra::seqs;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{
    Ask, Env, Event, Reply, Scope, Stop, Table as Tuples, Tuple, each, is_order,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::source_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept_columns::lemma_with;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{
    World, reached as reads_source, table as gives_table, term, time_or_missing, visible,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{event_row, fits_name, named, stored};
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_arguments, lemma_box, nth_argument};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, one, with};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Clock as Read, Edges};
use vstd::prelude::*;

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::asked::{asked_holds, heard_asked, lemma_smaller, no_rows, part_said};
use super::assigned::has_char;
#[cfg(verus_keep_ghost)]
use super::begun::{terms_ready, told_first};
#[cfg(verus_keep_ghost)]
use super::binned::{cut_reached, told_span};
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
use super::counted::{
    Ask as Counting, What, Word as Counted, among, are_asks, are_keys, grouped, is_name, read_all,
    tests,
};
#[cfg(verus_keep_ghost)]
use super::counted::{
    all_tested, are_fit, asked_all, clocked_as, grouped_as, is_plain_item, lemma_items_said,
    lemma_lasting,
};
#[cfg(verus_keep_ghost)]
use super::counted_flow::{all_few, groups_of, lemma_groups_flow};
#[cfg(verus_keep_ghost)]
use super::counted_hours::{hours_of, lemma_hours_flow};
#[cfg(verus_keep_ghost)]
use super::counted_lists::lists_settled;
#[cfg(verus_keep_ghost)]
use super::counted_said::{clocked_cols, grouped_cols, told_groups};
#[cfg(verus_keep_ghost)]
use super::counted_table::{all_ready, few_texts};
#[cfg(verus_keep_ghost)]
use super::counted_tests::{Source as Given, rows_reached};
#[cfg(verus_keep_ghost)]
use super::expression::cut_free;
#[cfg(verus_keep_ghost)]
use super::filled::{are_filled_in, refill_row, refills};
#[cfg(verus_keep_ghost)]
use super::flows::{
    as_told, asks_of, cols_of, flow_in, flows, goes_on, grown, is_row, lemma_aside_goes_on,
    lemma_asked, lemma_asked_before, lemma_declared, lemma_flows_on, lemma_goes_on_after,
    lemma_goes_on_same, lemma_grown_flags, lemma_grown_goes_on, lemma_noted_goes_on,
    lemma_wider_flow, may_run, names, order_known, rows_in,
};
#[cfg(verus_keep_ghost)]
use super::held::Whole;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{
    at as one_at, flag, option, option_flag, option_says, options_in, picks, same_row,
    texts_written,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{
    How, Of, Span, all_asked, cells_of, event_cut, grouped as grouped_rows, said_again, time_span,
    tstats_cells, tstats_command, tstats_counts, tstats_has, tstats_reads,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched, command, of_events, on_row};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, On, field, terms};
#[cfg(verus_keep_ghost)]
use super::plain::Does;
use super::plain::{Asked, Asks, Search, Source, Stage, Tstats};
use super::read::is_when;
#[cfg(verus_keep_ghost)]
use super::sorted::{keys_read, lemma_keys_read, read_at};
#[cfg(verus_keep_ghost)]
use super::table::Running;
use super::table::Table;
#[cfg(verus_keep_ghost)]
use super::tallied_fill::{
    fill_ready, goes_by_time, lemma_fill_groups, lemma_fill_ready, lemma_filled_groups,
    lemma_keys_filled, reads_no_key,
};
#[cfg(verus_keep_ghost)]
use super::tallied_span::{
    cut_cols, cut_events, have_times, lemma_cut_cols, lemma_cut_groups, lemma_cut_ready,
    span_ready, spans_reached, told_cut,
};
#[cfg(verus_keep_ghost)]
use super::windowed::{
    answers_bound, fails, has_index, index_bounds, inside_values, lemma_filter_fails, noted,
    reader_marks, source_in, window_asked, window_is,
};
#[cfg(verus_keep_ghost)]
use super::words::spelled;
#[cfg(verus_keep_ghost)]
use crate::form::Predicate;
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Plan, Why};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::made::{says, says_plan};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_filter_on, within};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, kept, tells, true_when};
use crate::words::Repeats;

/// The names, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- What is said
/// The name of the source that a `tstats` reads.
pub(in crate::spl) open spec fn source_of(of: Tstats) -> Text {
    match of.source {
        Source::Model(name) => name@,
        _ => "events"@,
    }
}

/// Whether the name of a source stands for that one alone: a model's has letters, digits and `_`,
/// and a source is read by a pattern where it has a `*`, or left out where it begins with a `-`.
pub(in crate::spl) open spec fn is_one(name: Text) -> bool {
    name.len() > 0 && !name.contains('*') && !name.contains('-')
}

/// Whether each option is one that says how the command runs, `summariesonly`, `fillnull_value` or
/// `span`, and is written once.
pub(in crate::spl) open spec fn quiet(of: Stage) -> bool {
    &&& options_in(
        of,
        seq![
            "summariesonly"@,
            "allow_old_summaries"@,
            "local"@,
            "include_reduced_buckets"@,
            "chunk_size"@,
            "fillnull_value"@,
            "span"@,
        ],
    )
    &&& forall|i: int|
        0 <= i < of.options@.len() && (#[trigger] of.options@[i]).name@ != "chunk_size"@
            && of.options@[i].name@ != "fillnull_value"@ && of.options@[i].name@ != "span"@
            ==> flag(of.options@[i].value@) is Some
}

/// The text of the keys that an event lacks, where one is written.
pub(in crate::spl) open spec fn filling(of: Stage) -> Option<Text> {
    option(of, "fillnull_value"@)
}

/// The span that is written.
pub(in crate::spl) open spec fn spanning(of: Stage) -> Option<Text> {
    option(of, "span"@)
}

/// Whether the parts of a `tstats` but its keys are such that it is proved.
#[verifier::opaque]
pub(in crate::spl) open spec fn told_parts(of: Stage, tstats: Tstats) -> bool {
    let items = tstats.items@;
    let asks = all_asked(items);
    &&& quiet(of)
    &&& !tstats.has_macro && !(tstats.source is Other)
    &&& is_one(source_of(tstats))
    &&& tstats.terms matches Some(search) ==> told_first(search)
    &&& items.len() > 0
    &&& forall|i: int| 0 <= i < items.len() ==> is_plain_item(#[trigger] items[i])
    &&& forall|i: int| 0 <= i < items.len() ==> !#[trigger] said_again(asks, i)
    &&& forall|i: int| 0 <= i < asks.len() ==> tstats_has(#[trigger] asks[i])
}

/// What is said of such parts.
#[verifier::spinoff_prover]
proof fn lemma_parts(of: Stage, tstats: Tstats)
    requires
        told_parts(of, tstats),
    ensures
        quiet(of),
        !tstats.has_macro && !(tstats.source is Other),
        is_one(source_of(tstats)),
        tstats.terms matches Some(search) ==> told_first(search),
        tstats.items@.len() > 0,
        forall|i: int| 0 <= i < tstats.items@.len() ==> is_plain_item(#[trigger] tstats.items@[i]),
        forall|i: int|
            0 <= i < tstats.items@.len() ==> !#[trigger] said_again(all_asked(tstats.items@), i),
        forall|j: int|
            0 <= j < all_asked(tstats.items@).len() ==> tstats_has(
                #[trigger] all_asked(tstats.items@)[j],
            ),
{
    hide(tstats_has);
    hide(all_asked);
    hide(quiet);
    hide(is_plain_item);
    hide(said_again);
    hide(told_first);
    hide(is_one);
    reveal(told_parts);
}

/// `tstats` has each aggregate of one whose parts are so.
#[verifier::spinoff_prover]
proof fn lemma_has(of: Stage, tstats: Tstats)
    requires
        told_parts(of, tstats),
    ensures
        forall|j: int|
            0 <= j < all_asked(tstats.items@).len() ==> tstats_has(
                #[trigger] all_asked(tstats.items@)[j],
            ),
{
    hide(quiet);
    hide(all_asked);
    hide(tstats_has);
    lemma_parts(of, tstats);
}

/// What is said without a span is not said of one with it, and both are said of such parts.
pub(in crate::spl) proof fn lemma_which(of: Stage, tstats: Tstats)
    ensures
        told_tstats(of, tstats) ==> told_parts(of, tstats) && spanning(of) is None
            && tstats.by is Some,
        told_spans(of, tstats) ==> told_parts(of, tstats) && spanning(of) is Some && filling(
            of,
        ) is None && tstats.by is Some,
{
    reveal(told_tstats);
    reveal(told_spans);
}

/// Whether something is said of a `tstats` without a span. The stage alone decides it.
#[verifier::opaque]
pub(in crate::spl) open spec fn told_tstats(of: Stage, tstats: Tstats) -> bool {
    let asks = all_asked(tstats.items@);
    &&& told_parts(of, tstats) && spanning(of) is None
    &&& tstats.by matches Some(by) && told_groups(of_events(), texts_of(by@), asks)
    &&& filling(of) matches Some(v) ==> v.len() > 0 && reads_no_key(texts_of(tstats.by->0@), asks)
}

/// Whether something is said of a `tstats` by `_time` with a span.
#[verifier::opaque]
pub(in crate::spl) open spec fn told_spans(of: Stage, tstats: Tstats) -> bool {
    &&& told_parts(of, tstats) && filling(of) is None
    &&& spanning(of) matches Some(t) && told_span(time_span(t))
    &&& tstats.by matches Some(by) && told_cut(texts_of(by@), all_asked(tstats.items@))
}

/// The span that it says.
pub(in crate::spl) open spec fn span_said(of: Stage) -> Span {
    time_span(spanning(of)->0)->0
}

/// Whether the window of a `tstats`, asked of a row, is within what it is proved for, as that of a
/// `search` is (`begun::window_ready`): here the last `earliest` and the last `latest` count.
pub(in crate::spl) open spec fn window_ready(on: On, of: Search) -> bool {
    &&& terms::whole_run(on)
    &&& forall|i: int|
        0 <= i < of.times@.len() ==> super::times::reachable(on, (#[trigger] of.times@[i]).value@)
    &&& answers_bound(on, of, true)
    &&& index_bounds(on, of)
    &&& !terms::window_fails(on, of, true)
}

/// Whether a run is one that the window and the terms are proved for.
pub(in crate::spl) open spec fn events_ready(g: Ground, whole: Whole, of: Search) -> bool {
    let s = asks_of(g, whole);
    &&& g.run.edges is RightOpen
    &&& window_ready(on_row(s, of_events(), Seq::empty()), of)
    &&& forall|i: int|
        0 <= i < g.run.events.len() ==> {
            let on = on_row(s, of_events(), event_row(#[trigger] g.run.events[i]));
            window_ready(on, of) && terms_ready(g, on, of)
        }
}

/// Whether this is what the host answers of an event asked whether it is summarised, wherever it is
/// asked: "which events are summarised, nobody can say" (`commands.toml`), but one answer there is.
pub(in crate::spl) open spec fn says_summarised(e: Env, row: Record, v: Value) -> bool {
    forall|ask: Ask|
        ask.call.name == "summariesonly"@ && ask.call.holds is None && ask.args == seq![
            Value::Map(visible(row)),
        ] ==> #[trigger] (e.boxes)(ask) == Reply::Gives(v)
}

/// Whether the host has one.
pub(in crate::spl) open spec fn is_answered(e: Env, row: Record) -> bool {
    exists|v: Value| says_summarised(e, row, v)
}

/// Whether an event is one of those that are read, with `summariesonly=t` or without.
pub(in crate::spl) open spec fn is_read(e: Env, some: bool, row: Record) -> bool {
    some ==> exists|v: Value| #[trigger] says_summarised(e, row, v) && one(v) == Value::Bool(true)
}

/// Whether a run is one that the events of a `tstats` are proved for: its window and its terms, and
/// what the host says of each event with `summariesonly=t`.
pub(in crate::spl) open spec fn reads_ready(
    g: Ground,
    whole: Whole,
    of: Stage,
    tstats: Tstats,
) -> bool {
    let s = asks_of(g, whole);
    let some = option_says(of, "summariesonly"@);
    &&& g.run.edges is RightOpen
    &&& match tstats.terms {
        Some(search) => events_ready(g, whole, search),
        None => terms::whole_run(on_row(s, of_events(), Seq::empty())),
    }
    &&& some ==> forall|i: int|
        0 <= i < g.run.events.len() ==> is_answered(g.env, event_row(#[trigger] g.run.events[i]))
}

/// Whether a run is one that a `tstats` is proved for: its events, and its aggregates of those that
/// it may count (`counted_flow::all_few`).
pub(in crate::spl) open spec fn tally_ready(
    g: Ground,
    whole: Whole,
    of: Stage,
    tstats: Tstats,
) -> bool {
    let s = asks_of(g, whole);
    let asks = all_asked(tstats.items@);
    let some = option_says(of, "summariesonly"@);
    &&& reads_ready(g, whole, of, tstats)
    &&& forall|rows: Seq<Record>, places: Seq<int>| #[trigger]
        tstats_reads(s, tstats, some, rows, places) ==> few_texts(s, of_events(), asks, rows)
            && rows_reached(s, of_events(), asks, rows) && match filling(of) {
            None => all_ready(s, of_events(), texts_of(tstats.by->0@), asks, rows),
            Some(v) => fill_ready(s, texts_of(tstats.by->0@), asks, rows, v),
        }
}

/// Whether a run is one that a `tstats` with a span is proved for (`tallied_span::span_ready`).
pub(in crate::spl) open spec fn spans_ready(
    g: Ground,
    whole: Whole,
    of: Stage,
    tstats: Tstats,
) -> bool {
    &&& reads_ready(g, whole, of, tstats)
    &&& forall|rows: Seq<Record>, places: Seq<int>| #[trigger]
        tstats_reads(asks_of(g, whole), tstats, option_says(of, "summariesonly"@), rows, places)
            ==> span_ready(
            asks_of(g, whole),
            texts_of(tstats.by->0@),
            span_said(of),
            all_asked(tstats.items@),
            rows,
        )
}

/// The events that a `tstats` may count, as a table.
pub(in crate::spl) open spec fn reads_events(whole: Whole, of: Stage, tstats: Tstats) -> spec_fn(
    Ground,
    Flow,
) -> bool {
    |g: Ground, f: Flow|
        {
            &&& (whole.runs)(g)
            &&& f.cols == of_events()
            &&& exists|places: Seq<int>| #[trigger]
                tstats_reads(
                    asks_of(g, whole),
                    tstats,
                    option_says(of, "summariesonly"@),
                    f.rows,
                    places,
                )
        }
}

/// What is known of the columns of what is grouped: the keys are filled where that is asked.
pub(in crate::spl) open spec fn keyed_cols(of: Stage, tstats: Tstats) -> Layout {
    match filling(of) {
        None => of_events(),
        Some(_) => texts_written(of_events(), texts_of(tstats.by->0@), false),
    }
}

/// The tables that are grouped.
pub(in crate::spl) open spec fn keyed_events(whole: Whole, of: Stage, tstats: Tstats) -> spec_fn(
    Ground,
    Flow,
) -> bool {
    match filling(of) {
        None => reads_events(whole, of, tstats),
        Some(v) => refills(
            of_events(),
            texts_of(tstats.by->0@),
            v,
            reads_events(whole, of, tstats),
        ),
    }
}

/// What an event is grouped by.
pub(in crate::spl) open spec fn keyed_cells(s: Searched, of: Stage, by: Seq<Text>) -> spec_fn(
    Record,
) -> Seq<Value> {
    match filling(of) {
        None => cells_of(s, of_events(), by),
        Some(v) => tstats_cells(s, by, None, Some(v)),
    }
}

/// The tables that a `tstats` may give, whatever stood before it: it reads none of that.
pub(in crate::spl) open spec fn tallies(whole: Whole, of: Stage) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, f: Flow|
        forall|before: Flow| #[trigger] command(asks_of(g, whole), of, true, before, f)
}

/// Whether a lowering is as it is before the first stage of a pipeline (`begun::starts`).
pub(in crate::spl) closed spec fn sets_out(me: Lowering) -> bool {
    &&& me.elements() == Map::<Text, Text>::empty()
    &&& !me.negated
    &&& !me.loose
}

/// No key of it is a time.
pub(in crate::spl) proof fn lemma_no_clock_there(of: Stage, tstats: Tstats)
    requires
        told_tstats(of, tstats),
    ensures
        !super::counted_said::has_clock(of_events(), texts_of(tstats.by->0@)),
{
    reveal(told_tstats);
}

/// What a lowering is where it is as before the first stage.
pub(in crate::spl) proof fn lemma_sets_out(me: Lowering)
    requires
        me.elements() == Map::<Text, Text>::empty(),
        !me.negated,
        !me.loose,
    ensures
        sets_out(me),
{
}

/// What the first stage promises where it is a `tstats`.
pub(in crate::spl) open spec fn tallied_so(
    was: Lowering,
    me: Lowering,
    to: Table,
    of: Stage,
    tstats: Tstats,
) -> bool {
    sets_out(was) && told_tstats(of, tstats) ==> {
        &&& goes_on(me, was)
        &&& cut_free(me, was) ==> grouped_cols(
            of_events(),
            texts_of(tstats.by->0@),
            all_asked(tstats.items@),
            cols_of(to),
        ) && to.order is By
        &&& cut_free(me, was) && (forall|g: Ground| #[trigger]
            (was.whole().runs)(g) ==> tally_ready(g, was.whole(), of, tstats)) ==> flows(
            me,
            to,
            tallies(was.whole(), of),
        )
    }
}

/// The same where it has a span.
pub(in crate::spl) open spec fn spanned_so(
    was: Lowering,
    me: Lowering,
    to: Table,
    of: Stage,
    tstats: Tstats,
) -> bool {
    sets_out(was) && told_spans(of, tstats) ==> {
        &&& goes_on(me, was)
        &&& cut_free(me, was) ==> clocked_cols(
            of_events(),
            texts_of(tstats.by->0@),
            all_asked(tstats.items@),
            cols_of(to),
        )
        &&& cut_free(me, was) && (forall|g: Ground| #[trigger]
            (was.whole().runs)(g) ==> spans_ready(g, was.whole(), of, tstats)) ==> flows(
            me,
            to,
            tallies(was.whole(), of),
        )
    }
}

/// Whether an event is one that the window and the terms leave.
spec fn holds_of(s: Searched, name: Text, of: Search, row: Record) -> bool {
    let on = on_row(s, of_events(), row);
    &&& one_at(row, "$source"@) == Value::Str(name)
    &&& terms::in_window(on, s.run, of, true)
    &&& of.terms matches Some(asked) ==> terms::holds(on, asked)
}

// ---- The source
/// What is known of a source with one name: it is read.
proof fn lemma_source_read(j: opentide_semantics::json::Json, name: Text) -> (p: means::Plan)
    requires
        is_node(j, "source"@, seq![("name"@, opentide_semantics::json::Json::Str(name))]),
        name.len() > 0,
    ensures
        says_plan(j, p),
{
    crate::made::nodes::lemma_source_is_read(j, name)
}

/// A name without a `*` fits itself alone.
proof fn lemma_fits_itself(name: Text, of: Text)
    requires
        !name.contains('*'),
    ensures
        fits_name(name, of) == (name == of),
    decreases name.len(),
{
    if name.len() == 0 {
        assert(name == of <==> of.len() == 0) by {
            if of.len() == 0 {
                assert(name =~= of);
            }
        }
    } else {
        assert(name[0] != '*') by {
            assert(name.contains(name[0]));
        }
        if of.len() > 0 {
            assert forall|i: int| 0 <= i < name.skip(1).len() implies name.skip(1)[i] != '*' by {
                assert(name.contains(name[i + 1]));
            }
            lemma_fits_itself(name.skip(1), of.skip(1));
            assert(name == of <==> name[0] == of[0] && name.skip(1) == of.skip(1)) by {
                if name[0] == of[0] && name.skip(1) == of.skip(1) {
                    assert(name =~= seq![name[0]] + name.skip(1));
                    assert(of =~= seq![of[0]] + of.skip(1));
                }
            }
        }
    }
}

/// A source with a name without a `*` is that one alone.
proof fn lemma_named_one(name: Text, source: Text)
    requires
        is_one(name),
    ensures
        named(seq![name], source) == (source == name),
{
    let names = seq![name];
    assert(names[0] == name && name.contains(name[0]));
    lemma_fits_itself(name, source);
}

/// The row of an event has its time and its source.
pub(in crate::spl) proof fn lemma_event_cells(v: Event)
    ensures
        one_at(event_row(v), "$time"@) == Value::Time(v.time),
        one_at(event_row(v), "$source"@) == Value::Str(v.source),
{
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    reveal_strlit("$source");
    assert("$time"@.len() == 5 && "$arrived"@.len() == 8 && "$id"@.len() == 3 && "$source"@.len()
        == 7);
    let bare = stored(v.fields);
    let time = with(bare, "$time"@, Value::Time(v.time));
    let arrived = with(time, "$arrived"@, Value::Time(v.arrived));
    let id = with(arrived, "$id"@, Value::Str(v.id));
    lemma_with(bare, "$time"@, Value::Time(v.time), "$time"@);
    lemma_with(time, "$arrived"@, Value::Time(v.arrived), "$time"@);
    lemma_with(arrived, "$id"@, Value::Str(v.id), "$time"@);
    lemma_with(id, "$source"@, Value::Str(v.source), "$time"@);
    lemma_with(id, "$source"@, Value::Str(v.source), "$source"@);
    reveal(column);
}

/// The row of an event as a tuple.
spec fn tuple_of(v: Event) -> Tuple {
    Tuple { row: event_row(v), behind: Set::empty().insert(v.id) }
}

/// The events of which something holds, as rows.
spec fn events_kept(events: Seq<Event>, keep: spec_fn(Record) -> bool) -> Tuples {
    events.filter(|v: Event| keep(event_row(v))).map_values(|v: Event| tuple_of(v))
}

/// Those of them of which something else holds too.
proof fn lemma_kept_events(
    events: Seq<Event>,
    a: spec_fn(Record) -> bool,
    b: spec_fn(Record) -> bool,
    both: spec_fn(Record) -> bool,
)
    requires
        forall|i: int|
            0 <= i < events.len() ==> {
                let row = event_row(#[trigger] events[i]);
                both(row) == (a(row) && b(row))
            },
    ensures
        kept(events_kept(events, a), b) == events_kept(events, both),
    decreases events.len(),
{
    reveal(Seq::filter);
    if events.len() > 0 {
        let rest = events.drop_last();
        let v = events.last();
        assert(events[events.len() - 1] == v);
        assert forall|i: int| 0 <= i < rest.len() implies {
            let row = event_row(#[trigger] rest[i]);
            both(row) == (a(row) && b(row))
        } by {
            assert(rest[i] == events[i]);
        }
        lemma_kept_events(rest, a, b, both);
        let of = |v: Event| tuple_of(v);
        let f = |v: Event| a(event_row(v));
        let g = |v: Event| both(event_row(v));
        assert(rest.filter(f).push(v).map_values(of) =~= rest.filter(f).map_values(of).push(
            tuple_of(v),
        ));
        assert(rest.filter(g).push(v).map_values(of) =~= rest.filter(g).map_values(of).push(
            tuple_of(v),
        ));
        let had = events_kept(rest, a);
        assert(had.push(tuple_of(v)).drop_last() =~= had);
        assert(had.push(tuple_of(v)).last() == tuple_of(v));
    }
}

/// The same events for what says the same of each.
proof fn lemma_same_events(events: Seq<Event>, a: spec_fn(Event) -> bool, b: spec_fn(Event) -> bool)
    requires
        forall|i: int| 0 <= i < events.len() ==> a(#[trigger] events[i]) == b(events[i]),
    ensures
        events.filter(a) == events.filter(b),
    decreases events.len(),
{
    reveal(Seq::filter);
    if events.len() > 0 {
        let rest = events.drop_last();
        assert(events[events.len() - 1] == events.last());
        assert forall|i: int| 0 <= i < rest.len() implies a(#[trigger] rest[i]) == b(rest[i]) by {
            assert(rest[i] == events[i]);
        }
        lemma_same_events(rest, a, b);
    }
}

/// The events of a `tstats`'s window, by their time.
spec fn in_ends(s: Searched, name: Text, of: Search) -> spec_fn(Record) -> bool {
    |row: Record|
        {
            let on = on_row(s, of_events(), row);
            let (from, to, edges) = terms::time_ends(on, s.run, of, true);
            one_at(row, "$source"@) == Value::Str(name) && terms::between_ends(
                terms::instant(field(on, "_time"@)),
                from,
                to,
                edges,
            )
        }
}

/// What a field of an event has for `_time`.
proof fn lemma_event_instant(s: Searched, v: Event)
    ensures
        terms::instant(field(on_row(s, of_events(), event_row(v)), "_time"@)) == Some(v.time),
{
    lemma_event_cells(v);
    let on = on_row(s, of_events(), event_row(v));
    assert(field(on, "_time"@) == one_at(event_row(v), "$time"@));
}

/// The source in the window of a search gives the events of that window.
#[verifier::spinoff_prover]
proof fn lemma_source_rows(
    w: World,
    whole: Whole,
    name: Text,
    of: Search,
    p: means::Plan,
    at: Scope,
)
    requires
        p matches means::Plan::Source { names, clock, window } && names == seq![name] && is_one(
            name,
        ) && clock == means::Choice::Set(Read::Time),
        ({
            let s = asks_of(ground(w), whole);
            &&& window_is(w, on_row(s, of_events(), Seq::empty()), of, true, p->Source_window)
            &&& forall|i: int|
                0 <= i < w.run.events.len() ==> window_is(
                    w,
                    on_row(s, of_events(), event_row(#[trigger] w.run.events[i])),
                    of,
                    true,
                    p->Source_window,
                )
        }),
    ensures
        gives_table(w, p, at) == Ok::<Tuples, Stop>(
            events_kept(w.run.events, in_ends(asks_of(ground(w), whole), name, of)),
        ),
{
    let s = asks_of(ground(w), whole);
    source_is(w, p, at);
    reveal(reads_source);
    reveal(gives);
    if let means::Plan::Source { names, clock, window } = p {
        assert(opentide_semantics::env::taken(w.env, clock) == Read::Time) by {
            reveal(opentide_semantics::env::taken);
        }
        let own = at.part(9);
        let none = on_row(s, of_events(), Seq::empty());
        let (from, to, edges) = match window {
            means::Reach::Between(a, b) => {
                let (x, y, _) = terms::time_ends(none, w.run, of, true);
                assert(gives(w, a, own.part(0), x) && gives(w, b, own.part(0), y));
                assert(gives(w, a, own.part(1), x) && gives(w, b, own.part(1), y));
                assert(crate::told::alike(own.part(0), own.part(0)));
                assert(crate::told::alike(own.part(1), own.part(1)));
                (x, y, Edges::RightOpen)
            },
            _ => (time_or_missing(w.run.start), time_or_missing(w.run.end), w.run.edges),
        };
        let read = |v: Event|
            {
                let at = if Read::Time is Time {
                    v.time
                } else {
                    v.arrived
                };
                &&& named(names, v.source)
                &&& match one(from) {
                    Value::Time(t) => t < at || (t == at && opentide_semantics::keys::first_in(
                        edges,
                    )),
                    _ => true,
                }
                &&& match one(to) {
                    Value::Time(t) => at < t || (t == at && opentide_semantics::keys::last_in(
                        edges,
                    )),
                    _ => true,
                }
            };
        let keep = in_ends(s, name, of);
        assert forall|i: int| 0 <= i < w.run.events.len() implies read(#[trigger] w.run.events[i])
            == keep(event_row(w.run.events[i])) by {
            let v = w.run.events[i];
            let on = on_row(s, of_events(), event_row(v));
            lemma_named_one(name, v.source);
            lemma_event_cells(v);
            lemma_event_instant(s, v);
            assert(window_is(w, on, of, true, window));
            if let means::Reach::Between(a, b) = window {
                let (x, y, _) = terms::time_ends(on, w.run, of, true);
                assert(gives(w, a, own.part(0), x) && gives(w, b, own.part(0), y));
                assert(from == x && to == y);
            }
        }
        lemma_same_events(w.run.events, read, |v: Event| keep(event_row(v)));
        assert(gives_table(w, p, at)->Ok_0 =~= events_kept(w.run.events, keep));
    }
}

// ---- The order
/// The events that are kept, in an order, are events that the command counts, each once.
#[verifier::spinoff_prover]
proof fn lemma_events_found(
    s: Searched,
    events: Seq<Event>,
    of: Tstats,
    some: bool,
    keeps: spec_fn(Record) -> bool,
    rows: Tuples,
    found: Seq<int>,
)
    requires
        s.events == events.map_values(|e: Event| event_row(e)),
        rows == events_kept(events, keeps),
        forall|i: int|
            0 <= i < events.len() ==> {
                let row = event_row(#[trigger] events[i]);
                &&& keeps(row) ==> tstats_counts(s, of, row)
                &&& !some && tstats_counts(s, of, row) ==> keeps(row)
            },
        is_order(found, rows.len()),
    ensures
        exists|places: Seq<int>| #[trigger]
            tstats_reads(s, of, some, flow_in(of_events(), rows, found).rows, places),
{
    let n = events.len();
    let numbers = Seq::new(n, |i: int| i);
    let read = |i: int| events[i];
    let keep = |v: Event| keeps(event_row(v));
    assert(numbers.map_values(read) =~= events);
    seqs::lemma_filter_map(numbers, read, keep);
    let g = |i: int| keep(read(i));
    let chosen = numbers.filter(g);
    crate::told::arranged::lemma_numbers_kept(n, g);
    lemma_same_events(events, |v: Event| keeps(event_row(v)), keep);
    assert(events.filter(keep) == chosen.map_values(read));
    assert(rows =~= chosen.map_values(|i: int| tuple_of(events[i])));
    let places = found.map_values(|i: int| chosen[i]);
    let out = flow_in(of_events(), rows, found).rows;
    assert forall|i: int| 0 <= i < places.len() implies chosen.contains(#[trigger] places[i])
        && out[i] == s.events[places[i]] && 0 <= places[i] < n by {
        assert(0 <= found[i] < chosen.len());
        assert(chosen.contains(chosen[found[i]]));
    }
    assert forall|i: int, j: int| 0 <= i < j < places.len() implies places[i] != places[j] by {
        assert(found[i] != found[j]);
    }
    assert(picks(of_events(), s.events, out, places));
    assert forall|k: int| 0 <= k < s.events.len() implies (places.contains(k) <==> keeps(
        #[trigger] s.events[k],
    )) by {
        assert(s.events[k] == event_row(events[k]));
        assert(chosen.contains(k) <==> g(k));
        if places.contains(k) {
            let i = choose|i: int| 0 <= i < places.len() && places[i] == k;
            assert(chosen.contains(places[i]));
        }
        if chosen.contains(k) {
            let i = choose|i: int| 0 <= i < chosen.len() && chosen[i] == k;
            crate::told::arranged::lemma_order_has(found, rows.len(), i);
            let j = choose|j: int| 0 <= j < found.len() && found[j] == i;
            assert(places[j] == k);
        }
    }
    assert(forall|i: int|
        0 <= i < places.len() ==> tstats_counts(s, of, s.events[#[trigger] places[i]])) by {
        assert forall|i: int| 0 <= i < places.len() implies tstats_counts(
            s,
            of,
            s.events[#[trigger] places[i]],
        ) by {
            assert(places.contains(places[i]));
            assert(keeps(s.events[places[i]]));
            assert(s.events[places[i]] == event_row(events[places[i]]));
        }
    }
    assert forall|k: int|
        !some && 0 <= k < s.events.len() && tstats_counts(
            s,
            of,
            #[trigger] s.events[k],
        ) implies places.contains(k) by {
        assert(s.events[k] == event_row(events[k]));
        assert(keeps(s.events[k]));
    }
    assert(tstats_reads(s, of, some, out, places));
}

// ---- The table
/// The events of a search's window, by their time and by when they came.
spec fn in_window(s: Searched, name: Text, of: Search) -> spec_fn(Record) -> bool {
    |row: Record|
        in_ends(s, name, of)(row) && terms::indexed_within(on_row(s, of_events(), row), of.times@)
}

/// What the window leaves of the events.
#[verifier::spinoff_prover]
proof fn lemma_window_rows(
    was: Lowering,
    base: Table,
    name: Text,
    of: Search,
    w: World,
    p: means::Plan,
    at: Scope,
)
    requires
        cols_of(base) == of_events(),
        was.elements() == Map::<Text, Text>::empty(),
        has_plans(w, names(was)),
        is_one(name),
        events_ready(ground(w), was.whole(), of),
        source_in(p) matches means::Plan::Source { names, clock, window } && names == seq![name]
            && clock == means::Choice::Set(Read::Time),
        forall|on: On| #[trigger]
            window_asked(was, on, w, of) && answers_bound(on, of, true) && !terms::window_fails(
                on,
                of,
                true,
            ) ==> window_is(w, on, of, true, source_in(p)->Source_window),
        has_index(of) ==> p is Filter && forall|on: On, here: Scope|
            was.fits(base, on, w, here) && window_asked(was, on, w, of) && index_bounds(on, of)
                ==> tells(w, p->Filter_condition, here, terms::indexed_within(on, of.times@)),
        !has_index(of) ==> p is Source,
    ensures
        gives_table(w, p, at) == Ok::<Tuples, Stop>(
            events_kept(w.run.events, in_window(asks_of(ground(w), was.whole()), name, of)),
        ),
{
    let g = ground(w);
    let whole = was.whole();
    let s = asks_of(g, whole);
    let source = source_in(p);
    lemma_declared(was, w);
    assert forall|row: Record|
        window_ready(#[trigger] on_row(s, of_events(), row), of) implies window_asked(
        was,
        on_row(s, of_events(), row),
        w,
        of,
    ) by {}
    let none = on_row(s, of_events(), Seq::empty());
    assert(window_asked(was, none, w, of));
    assert forall|i: int| 0 <= i < w.run.events.len() implies window_is(
        w,
        on_row(s, of_events(), event_row(#[trigger] w.run.events[i])),
        of,
        true,
        source->Source_window,
    ) by {
        let on = on_row(s, of_events(), event_row(g.run.events[i]));
        assert(window_ready(on, of));
        assert(window_asked(was, on, w, of));
    }
    let events = w.run.events;
    let (early, all) = (in_ends(s, name, of), in_window(s, name, of));
    if has_index(of) {
        let keep = |row: Record| terms::indexed_within(on_row(s, of_events(), row), of.times@);
        let good = |row: Record|
            exists|i: int| 0 <= i < events.len() && event_row(#[trigger] events[i]) == row;
        lemma_source_rows(w, whole, name, of, source, at.part(0));
        let rows = gives_table(w, source, at.part(0))->Ok_0;
        assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {
            lemma_one_kept(events, early, i);
        }
        assert forall|here: Scope| within(here, at) && good(here.row) implies #[trigger] tells(
            w,
            p->Filter_condition,
            here,
            keep(here.row),
        ) by {
            let i = choose|i: int|
                0 <= i < events.len() && event_row(#[trigger] events[i]) == here.row;
            let on = on_row(s, of_events(), here.row);
            assert(window_ready(on_row(s, of_events(), event_row(g.run.events[i])), of));
            assert(window_asked(was, on, w, of));
            assert(is_row(g, whole, of_events(), event_row(g.run.events[i])));
            lemma_asked(was, base, w, here);
            assert(was.fits(base, on, w, here));
        }
        lemma_filter_on(w, p, at, keep, good);
        lemma_kept_events(events, early, keep, all);
    } else {
        lemma_source_rows(w, whole, name, of, source, at);
        assert forall|i: int| 0 <= i < events.len() implies early(event_row(#[trigger] events[i]))
            == all(event_row(events[i])) by {
            lemma_no_index(on_row(s, of_events(), event_row(events[i])), of);
        }
        lemma_same_events(events, |v: Event| early(event_row(v)), |v: Event| all(event_row(v)));
    }
}

/// A search with no term of the time of indexing asks nothing of it.
proof fn lemma_no_index(on: On, of: Search)
    requires
        !has_index(of),
    ensures
        terms::indexed_within(on, of.times@),
{
    assert forall|i: int| 0 <= i < of.times@.len() implies !terms::by_index(
        (#[trigger] of.times@[i]).word@,
    ) by {}
}

/// A row that is kept is an event's.
proof fn lemma_one_kept(events: Seq<Event>, keep: spec_fn(Record) -> bool, i: int)
    requires
        0 <= i < events_kept(events, keep).len(),
    ensures
        exists|k: int|
            0 <= k < events.len() && event_row(#[trigger] events[k]) == events_kept(
                events,
                keep,
            )[i].row && keep(event_row(events[k])),
{
    let f = |v: Event| keep(event_row(v));
    let those = events.filter(f);
    assert(those.contains(those[i]));
    events.lemma_filter_contains_rev(f, those[i]);
    let k = choose|k: int| 0 <= k < events.len() && events[k] == those[i];
    seqs::lemma_filter_has(events, f, those[i]);
    assert(event_row(events[k]) == events_kept(events, keep)[i].row);
}

/// The events that a predicate keeps of some events.
#[verifier::spinoff_prover]
proof fn lemma_narrowed(
    w: World,
    p: means::Plan,
    at: Scope,
    had: spec_fn(Record) -> bool,
    keep: spec_fn(Record) -> bool,
    all: spec_fn(Record) -> bool,
)
    requires
        p matches means::Plan::Filter { input, condition } && gives_table(w, *input, at.part(0))
            == Ok::<Tuples, Stop>(events_kept(w.run.events, had)),
        forall|here: Scope, i: int|
            within(here, at) && 0 <= i < w.run.events.len() && here.row == event_row(
                #[trigger] w.run.events[i],
            ) ==> #[trigger] tells(w, p->Filter_condition, here, keep(here.row)),
        forall|i: int|
            0 <= i < w.run.events.len() ==> {
                let row = event_row(#[trigger] w.run.events[i]);
                all(row) == (had(row) && keep(row))
            },
    ensures
        gives_table(w, p, at) == Ok::<Tuples, Stop>(events_kept(w.run.events, all)),
{
    let events = w.run.events;
    let good = |row: Record|
        exists|i: int| 0 <= i < events.len() && event_row(#[trigger] events[i]) == row;
    let rows = gives_table(w, *p->Filter_input, at.part(0))->Ok_0;
    assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {
        lemma_one_kept(events, had, i);
    }
    assert forall|here: Scope| within(here, at) && good(here.row) implies #[trigger] tells(
        w,
        p->Filter_condition,
        here,
        keep(here.row),
    ) by {
        let i = choose|i: int| 0 <= i < events.len() && event_row(#[trigger] events[i]) == here.row;
        assert(here.row == event_row(w.run.events[i]));
    }
    lemma_filter_on(w, p, at, keep, good);
    lemma_kept_events(events, had, keep, all);
}

/// Whether a term asks the host of the whole event whether it is summarised.
spec fn asks_summaries(p: means::Predicate) -> bool {
    p matches means::Predicate::Truth(x) && (x matches means::Term::Opaque(call) && {
        &&& call.name == "summariesonly"@
        &&& call.args == seq![means::Argument::Row]
        &&& call.holds is None
    })
}

/// It tells what the host says.
#[verifier::spinoff_prover]
proof fn lemma_summaries_tell(w: World, p: means::Predicate, at: Scope, v: Value)
    requires
        asks_summaries(p),
        says_summarised(w.env, at.row, v),
    ensures
        tells(w, p, at, is_read(w.env, true, at.row)),
{
    let x = p->Truth_0;
    let call = x->Opaque_0;
    let args = seq![Value::Map(visible(at.row))];
    assert(gives(w, x, at, v)) by {
        reveal(gives);
        assert forall|here: Scope| #[trigger] crate::told::alike(here, at) implies (term(
            w,
            x,
            here,
        ) matches Ok(u) && u == v) by {
            let f = nth_argument(w, call.args, here);
            lemma_box(w, call, here);
            crate::told::lemma_each(1, f);
            lemma_arguments(w, call.args, here);
            assert(f(0) == Ok::<Value, Stop>(args[0]));
            if let Ok(of) = each(1, f) {
                assert(f(0) == Ok::<Value, Stop>(of[0]));
                assert(of =~= args);
                let ask = Ask { call, args: of, inputs: Seq::empty(), site: here.site };
                assert((w.env.boxes)(ask) == Reply::Gives(v));
            }
        }
    }
    crate::told::lemma_truth_tells(w, x, at, v);
    assert(is_read(w.env, true, at.row) == (one(v) == Value::Bool(true))) by {
        if is_read(w.env, true, at.row) {
            let u = choose|u: Value| #[trigger]
                says_summarised(w.env, at.row, u) && one(u) == Value::Bool(true);
            let ask = Ask { call, args, inputs: Seq::empty(), site: at.site };
            assert((w.env.boxes)(ask) == Reply::Gives(v));
            assert((w.env.boxes)(ask) == Reply::Gives(u));
        }
    }
}

// ---- What is read
/// What a plan over the source in its window is: the box of the summaries, where they are asked
/// for, and the test of the terms, where there are some.
spec fn is_narrow(read: Table, some: bool, test: Option<Predicate>, p: means::Plan) -> bool {
    let within = |some: bool, q: means::Plan|
        if some {
            q matches means::Plan::Filter { input, condition } && asks_summaries(condition)
                && says_plan(read.plan.formal(), *input)
        } else {
            says_plan(read.plan.formal(), q)
        };
    match test {
        Some(test) => p matches means::Plan::Filter { input, condition } && says(
            test.formal(),
            condition,
        ) && within(some, *input),
        None => within(some, p),
    }
}

/// The search that a `tstats` writes: with no `where`, one that says nothing.
spec fn is_written(of: Search, tstats: Tstats) -> bool {
    match tstats.terms {
        Some(search) => of == search,
        None => of.terms is None && of.times@.len() == 0,
    }
}

/// A search that says nothing leaves the run's window, and is within what is proved.
proof fn lemma_says_nothing(s: Searched, of: Search, row: Record)
    requires
        of.terms is None && of.times@.len() == 0,
        terms::whole_run(on_row(s, of_events(), row)),
    ensures
        window_ready(on_row(s, of_events(), row), of),
        terms::time_ends(on_row(s, of_events(), row), s.run, of, true) == (
            time_or_missing(s.run.start),
            time_or_missing(s.run.end),
            s.run.edges,
        ),
{
}

/// A run that a `tstats` is proved for is one that its search is.
#[verifier::spinoff_prover]
proof fn lemma_events_ready(g: Ground, whole: Whole, of: Stage, tstats: Tstats, search: Search)
    requires
        reads_ready(g, whole, of, tstats),
        is_written(search, tstats),
    ensures
        events_ready(g, whole, search),
{
    let s = asks_of(g, whole);
    if tstats.terms is None {
        lemma_says_nothing(s, search, Seq::empty());
        assert forall|i: int| 0 <= i < g.run.events.len() implies {
            let on = on_row(s, of_events(), event_row(#[trigger] g.run.events[i]));
            window_ready(on, search) && terms_ready(g, on, search)
        } by {
            lemma_says_nothing(s, search, event_row(g.run.events[i]));
        }
    }
}

/// An event that is left is one that the command counts.
proof fn lemma_counts(s: Searched, tstats: Tstats, search: Search, row: Record)
    requires
        !(tstats.source is Other),
        is_written(search, tstats),
        tstats.terms is None ==> terms::whole_run(on_row(s, of_events(), row)),
    ensures
        tstats_counts(s, tstats, row) == holds_of(s, source_of(tstats), search, row),
{
    if tstats.terms is None {
        lemma_says_nothing(s, search, row);
    }
}

/// The plan of what is read gives the events that the window, the host and the terms leave.
#[verifier::spinoff_prover]
proof fn lemma_read_rows(
    was: Lowering,
    base: Table,
    read: Table,
    name: Text,
    of: Search,
    some: bool,
    test: Option<Predicate>,
    cuts: Map<Text, Text>,
    w: World,
    p: means::Plan,
    at: Scope,
)
    requires
        cols_of(base) == of_events(),
        was.elements() == Map::<Text, Text>::empty(),
        !was.negated,
        !was.loose,
        has_plans(w, names(was)),
        spelled(cuts, ground(w).own),
        told_first(of),
        events_ready(ground(w), was.whole(), of),
        some ==> forall|i: int|
            0 <= i < w.run.events.len() ==> is_answered(
                w.env,
                event_row(#[trigger] w.run.events[i]),
            ),
        match of.terms {
            Some(asked) => test matches Some(test) && part_said(was, cuts, base, test, asked),
            None => test is None,
        },
        is_narrow(read, some, test, p),
        forall|q: means::Plan, here: Scope| #[trigger]
            says_plan(read.plan.formal(), q) ==> #[trigger] gives_table(w, q, here) == Ok::<
                Tuples,
                Stop,
            >(events_kept(w.run.events, in_window(asks_of(ground(w), was.whole()), name, of))),
    ensures
        gives_table(w, p, at) == Ok::<Tuples, Stop>(
            events_kept(
                w.run.events,
                |row: Record|
                    holds_of(asks_of(ground(w), was.whole()), name, of, row) && is_read(
                        w.env,
                        some,
                        row,
                    ),
            ),
        ),
{
    let g = ground(w);
    let whole = was.whole();
    let s = asks_of(g, whole);
    let events = w.run.events;
    lemma_declared(was, w);
    let early = in_window(s, name, of);
    let summed = |row: Record| is_read(w.env, some, row);
    let both = |row: Record| early(row) && summed(row);
    let terms_hold = |row: Record|
        of.terms matches Some(asked) ==> terms::holds(on_row(s, of_events(), row), asked);
    let all = |row: Record| holds_of(s, name, of, row) && is_read(w.env, some, row);
    assert forall|i: int| 0 <= i < events.len() implies {
        let row = event_row(#[trigger] events[i]);
        all(row) == (both(row) && terms_hold(row))
    } by {
        assert(window_ready(on_row(s, of_events(), event_row(g.run.events[i])), of));
    }
    let (inner, place) = match test {
        Some(_) => (*p->Filter_input, at.part(0)),
        None => (p, at),
    };
    assert(gives_table(w, inner, place) == Ok::<Tuples, Stop>(events_kept(events, both))) by {
        if some {
            assert(says_plan(read.plan.formal(), *inner->Filter_input));
            assert forall|here: Scope, i: int|
                within(here, place) && 0 <= i < events.len() && here.row == event_row(
                    #[trigger] events[i],
                ) implies #[trigger] tells(w, inner->Filter_condition, here, summed(here.row)) by {
                assert(is_answered(w.env, event_row(w.run.events[i])));
                let v = choose|v: Value| says_summarised(w.env, event_row(events[i]), v);
                lemma_summaries_tell(w, inner->Filter_condition, here, v);
            }
            lemma_narrowed(w, inner, place, early, summed, both);
        } else {
            assert(says_plan(read.plan.formal(), inner));
            lemma_same_events(
                events,
                |v: Event| early(event_row(v)),
                |v: Event| both(event_row(v)),
            );
        }
    }
    if let Some(asked) = of.terms {
        let test = test->0;
        assert forall|here: Scope, i: int|
            within(here, at) && 0 <= i < events.len() && here.row == event_row(
                #[trigger] events[i],
            ) implies #[trigger] tells(w, p->Filter_condition, here, terms_hold(here.row)) by {
            let on = on_row(s, of_events(), here.row);
            assert(is_row(g, whole, of_events(), event_row(g.run.events[i])));
            assert(terms_ready(g, on_row(s, of_events(), event_row(g.run.events[i])), of));
            lemma_asked(was, base, w, here);
            assert(was.fits(base, on, w, here));
            assert(heard_asked(cuts, on, w, asked, false));
            assert(true_when(w, test, here, asked_holds(on, asked, false, false)));
        }
        lemma_narrowed(w, p, at, both, terms_hold, all);
    } else {
        lemma_same_events(events, |v: Event| both(event_row(v)), |v: Event| all(event_row(v)));
    }
}

/// The key of the events' order.
spec fn by_time() -> Seq<(Text, bool)> {
    seq![("_time"@, true)]
}

/// The table of what is read is one of the events that the command may count.
#[verifier::spinoff_prover]
proof fn lemma_read_flow(
    me: Lowering,
    whole: Whole,
    to: Table,
    of: Stage,
    tstats: Tstats,
    search: Search,
)
    requires
        me.whole() == whole,
        me.elements() == Map::<Text, Text>::empty(),
        cols_of(to) == of_events(),
        !(tstats.source is Other),
        is_written(search, tstats),
        to.order matches Running::By(keys) && keys_read(of_events(), keys@, by_time()),
        forall|g: Ground| #[trigger] (whole.runs)(g) ==> reads_ready(g, whole, of, tstats),
        forall|w: World, p: means::Plan, at: Scope|
            has_plans(w, names(me)) && #[trigger] says_plan(to.plan.formal(), p)
                ==> #[trigger] gives_table(w, p, at) == Ok::<Tuples, Stop>(
                events_kept(
                    w.run.events,
                    |row: Record|
                        holds_of(asks_of(ground(w), whole), source_of(tstats), search, row)
                            && is_read(w.env, option_says(of, "summariesonly"@), row),
                ),
            ),
    ensures
        flows(me, to, reads_events(whole, of, tstats)),
{
    reveal(flows);
    let all = names(me);
    let cols = of_events();
    let some = option_says(of, "summariesonly"@);
    let values = read_at(cols, by_time());
    let may = reads_events(whole, of, tstats);
    if let Running::By(keys) = to.order {
        lemma_keys_read(me, cols, keys@, by_time());
        assert(order_known(all, to.order, values));
        let told = as_told(whole, cols, to.order, values, may);
        assert(table_of(to.plan.formal(), all, told)) by {
            reveal(table_of);
            assert forall|w: World, p: means::Plan, at: Scope|
                has_plans(w, all) && #[trigger] says_plan(to.plan.formal(), p) implies (
            #[trigger] gives_table(w, p, at) matches Ok(rows) && told(ground(w), rows)) by {
                let g = ground(w);
                let s = asks_of(g, whole);
                let rows = gives_table(w, p, at)->Ok_0;
                let keep = |row: Record|
                    holds_of(s, source_of(tstats), search, row) && is_read(w.env, some, row);
                lemma_declared(me, w);
                assert((whole.runs)(g));
                assert(reads_ready(g, whole, of, tstats));
                assert forall|i: int| 0 <= i < rows.len() implies is_row(
                    g,
                    whole,
                    cols,
                    (#[trigger] rows[i]).row,
                ) by {
                    lemma_one_kept(w.run.events, keep, i);
                    let k = choose|k: int|
                        0 <= k < w.run.events.len() && event_row(#[trigger] w.run.events[k])
                            == rows[i].row && keep(event_row(w.run.events[k]));
                    assert(is_row(g, whole, cols, event_row(g.run.events[k])));
                }
                assert forall|i: int| 0 <= i < w.run.events.len() implies {
                    let row = event_row(#[trigger] w.run.events[i]);
                    &&& keep(row) ==> tstats_counts(s, tstats, row)
                    &&& !some && tstats_counts(s, tstats, row) ==> keep(row)
                } by {
                    lemma_counts(s, tstats, search, event_row(w.run.events[i]));
                }
                assert forall|found: Seq<int>| #[trigger]
                    may_run(g, to.order, values, rows, found) implies may(
                    g,
                    flow_in(cols, rows, found),
                ) by {
                    lemma_events_found(s, w.run.events, tstats, some, keep, rows, found);
                }
            }
        }
        assert(order_known(names(me), to.order, values) && table_of(
            to.plan.formal(),
            names(me),
            as_told(me.whole(), cols_of(to), to.order, values, may),
        ));
    }
}

/// What is known of the window's table and its plans, as `Lowering::window` has it.
spec fn is_windowed(mid: Lowering, base: Table, read: Table, of: Search) -> bool {
    &&& read == (Table { plan: read.plan, listed: read.listed, ..base })
    &&& forall|p: means::Plan, q: means::Plan|
        #![trigger says_plan(read.plan.formal(), p), says_plan(base.plan.formal(), q)]
        says_plan(read.plan.formal(), p) && says_plan(base.plan.formal(), q)
            ==> super::windowed::source_alike(source_in(p), q)
    &&& forall|on: On, w: World, p: means::Plan, q: means::Plan|
        #![trigger says_plan(read.plan.formal(), p), says_plan(base.plan.formal(), q), window_asked(mid, on, w, of)]
        window_asked(mid, on, w, of) && answers_bound(on, of, true) && w.run.edges
            == Edges::RightOpen && says_plan(read.plan.formal(), p) && says_plan(
            base.plan.formal(),
            q,
        ) ==> if terms::window_fails(on, of, true) {
            fails(w, p)
        } else {
            window_is(w, on, of, true, source_in(p)->Source_window)
        }
    &&& !has_index(of) ==> forall|p: means::Plan, q: means::Plan|
        #![trigger says_plan(read.plan.formal(), p), says_plan(base.plan.formal(), q)]
        says_plan(read.plan.formal(), p) && says_plan(base.plan.formal(), q) ==> p is Source
    &&& has_index(of) ==> forall|p: means::Plan| #[trigger]
        says_plan(read.plan.formal(), p) ==> {
            &&& p is Filter
            &&& forall|on: On, w: World, at: Scope|
                mid.fits(base, on, w, at) && window_asked(mid, on, w, of) && index_bounds(on, of)
                    ==> tells(w, p->Filter_condition, at, terms::indexed_within(on, of.times@))
        }
}

/// Whether a table is that of a source, newest first.
spec fn is_source(base: Table, name: Text) -> bool {
    &&& cols_of(base) == of_events()
    &&& base.order matches Running::By(keys) && keys@.len() == 1 && keys@[0].1
        && super::table::reads(keys@[0].0, "$time"@) && keys@[0].0.formal()
        == super::pins::field_json("$time"@)
    &&& is_node(
        base.plan.formal(),
        "source"@,
        seq![("name"@, opentide_semantics::json::Json::Str(name))],
    )
    &&& forall|q: means::Plan| #[trigger]
        says_plan(base.plan.formal(), q) ==> (q matches means::Plan::Source { names, clock, window }
            && names == seq![name] && clock == means::Choice::Set(Read::Time))
}

/// What is said of the table of the events that are read.
spec fn read_so(was: Lowering, me: Lowering, to: Table, of: Stage, tstats: Tstats) -> bool {
    &&& goes_on(me, was)
    &&& me.whole() == was.whole()
    &&& me.elements() == Map::<Text, Text>::empty()
    &&& cols_of(to) == of_events()
    &&& to.order is By
    &&& (forall|g: Ground| #[trigger]
        (was.whole().runs)(g) ==> reads_ready(g, was.whole(), of, tstats)) ==> flows(
        me,
        to,
        reads_events(was.whole(), of, tstats),
    )
}

/// What is said of the table that is grouped.
spec fn keyed_so(was: Lowering, me: Lowering, to: Table, of: Stage, tstats: Tstats) -> bool {
    &&& goes_on(me, was)
    &&& me.whole() == was.whole()
    &&& me.elements() == Map::<Text, Text>::empty()
    &&& cols_of(to) == keyed_cols(of, tstats)
    &&& to.order is By
    &&& (forall|g: Ground| #[trigger]
        (was.whole().runs)(g) ==> tally_ready(g, was.whole(), of, tstats)) ==> flows(
        me,
        to,
        keyed_events(was.whole(), of, tstats),
    )
}

/// What the lowering reads of the events.
#[verifier::spinoff_prover]
proof fn lemma_reads(
    was: Lowering,
    asked: Lowering,
    mid: Lowering,
    me: Lowering,
    base: Table,
    read: Table,
    to: Table,
    of: Stage,
    tstats: Tstats,
    search: Search,
    test: Option<Predicate>,
)
    requires
        sets_out(was),
        !(tstats.source is Other),
        is_one(source_of(tstats)),
        told_first(search),
        is_written(search, tstats),
        asked == (Lowering { timed: asked.timed, loose: asked.loose, ..was }),
        !asked.loose,
        grown(mid, asked),
        mid.negated == asked.negated,
        me.stays(mid),
        is_source(base, source_of(tstats)),
        match search.terms {
            Some(terms) => test matches Some(test) && part_said(
                asked,
                mid.session.cuts(),
                base,
                test,
                terms,
            ),
            None => test is None,
        },
        is_windowed(mid, base, read, search),
        to == (Table { plan: to.plan, ..read }),
        forall|p: means::Plan| #[trigger]
            says_plan(to.plan.formal(), p) ==> is_narrow(
                read,
                option_says(of, "summariesonly"@),
                test,
                p,
            ),
    ensures
        read_so(was, me, to, of, tstats),
{
    let whole = was.whole();
    let name = source_of(tstats);
    let some = option_says(of, "summariesonly"@);
    lemma_grown_goes_on(mid, asked);
    lemma_noted_goes_on(me, mid);
    lemma_goes_on_after(me, mid, asked);
    lemma_grown_flags(asked, was);
    lemma_grown_goes_on(asked, was);
    lemma_goes_on_after(me, asked, was);
    lemma_goes_on_same(me, was);
    lemma_goes_on_same(mid, asked);
    lemma_goes_on_same(asked, was);
    let q = lemma_source_read(base.plan.formal(), name);
    if forall|g: Ground| #[trigger] (whole.runs)(g) ==> reads_ready(g, whole, of, tstats) {
        assert forall|w: World, p: means::Plan, at: Scope|
            has_plans(w, names(me)) && #[trigger] says_plan(
                to.plan.formal(),
                p,
            ) implies #[trigger] gives_table(w, p, at) == Ok::<Tuples, Stop>(
            events_kept(
                w.run.events,
                |row: Record|
                    holds_of(asks_of(ground(w), whole), name, search, row) && is_read(
                        w.env,
                        some,
                        row,
                    ),
            ),
        ) by {
            let g = ground(w);
            lemma_declared(me, w);
            lemma_asked_before(me, mid, w);
            lemma_asked_before(mid, asked, w);
            lemma_declared(mid, w);
            assert(reads_ready(g, whole, of, tstats));
            lemma_events_ready(g, whole, of, tstats, search);
            assert forall|input: means::Plan, here: Scope| #[trigger]
                says_plan(read.plan.formal(), input) implies #[trigger] gives_table(w, input, here)
                == Ok::<Tuples, Stop>(
                events_kept(w.run.events, in_window(asks_of(g, whole), name, search)),
            ) by {
                assert(super::windowed::source_alike(source_in(input), q));
                lemma_window_rows(mid, base, name, search, w, input, here);
            }
            assert forall|i: int| some && 0 <= i < w.run.events.len() implies is_answered(
                w.env,
                event_row(#[trigger] w.run.events[i]),
            ) by {
                let one = g.run.events[i];
                assert(is_answered(g.env, event_row(one)));
            }
            lemma_read_rows(
                asked,
                base,
                read,
                name,
                search,
                some,
                test,
                mid.session.cuts(),
                w,
                p,
                at,
            );
        }
        if let Running::By(keys) = to.order {
            assert(super::meaning::place_of(of_events(), "_time"@) == "$time"@);
            assert(keys_read(of_events(), keys@, by_time()));
        }
        lemma_read_flow(me, whole, to, of, tstats, search);
    }
}

// ---- The groups
/// The table that is grouped is that of the events, or those with their keys filled.
#[verifier::spinoff_prover]
proof fn lemma_keyed(was: Lowering, me: Lowering, read: Table, to: Table, of: Stage, tstats: Tstats)
    requires
        told_tstats(of, tstats),
        read_so(was, me, read, of, tstats),
        match filling(of) {
            None => to == read,
            Some(v) => are_filled_in(cols_of(read), texts_of(tstats.by->0@)) ==> {
                &&& cols_of(to) == texts_written(cols_of(read), texts_of(tstats.by->0@), false)
                &&& read.order is By ==> to.order is By
                &&& forall|me: Lowering, may: spec_fn(Ground, Flow) -> bool|
                    #![trigger flows(me, read, may)]
                    flows(me, read, may) ==> flows(
                        me,
                        to,
                        refills(cols_of(read), texts_of(tstats.by->0@), v, may),
                    )
            },
        },
    ensures
        keyed_so(was, me, to, of, tstats),
        told_groups(cols_of(to), texts_of(tstats.by->0@), all_asked(tstats.items@)),
{
    hide(reads_ready);
    hide(tstats_reads);
    hide(few_texts);
    hide(all_ready);
    hide(rows_reached);
    hide(fill_ready);
    hide(reads_events);
    hide(refills);
    hide(told_groups);
    hide(are_filled_in);
    reveal(told_tstats);
    lemma_has(of, tstats);
    assert(forall|g: Ground| #[trigger]
        (was.whole().runs)(g) && tally_ready(g, was.whole(), of, tstats) ==> reads_ready(
            g,
            was.whole(),
            of,
            tstats,
        ));
    lemma_keys_filled(texts_of(tstats.by->0@), all_asked(tstats.items@));
    if filling(of) is Some {
        lemma_filled_groups(texts_of(tstats.by->0@), all_asked(tstats.items@), cols_of(to));
    }
}

/// The options of a `tstats` that is proved are such as the command is said of.
#[verifier::spinoff_prover]
proof fn lemma_quiet(of: Stage)
    requires
        quiet(of),
    ensures
        options_in(
            of,
            seq![
                "summariesonly"@,
                "prestats"@,
                "append"@,
                "fillnull_value"@,
                "span"@,
                "datamodel"@,
                "allow_old_summaries"@,
                "local"@,
                "include_reduced_buckets"@,
                "chunk_size"@,
            ],
        ),
        option(of, "prestats"@) is None && option(of, "append"@) is None,
        option_flag(of, "summariesonly"@),
{
    letters!["summariesonly" "prestats" "append" "fillnull_value" "span" "datamodel" "allow_old_summaries" "local" "include_reduced_buckets" "chunk_size"];
    let few = seq![
        "summariesonly"@,
        "allow_old_summaries"@,
        "local"@,
        "include_reduced_buckets"@,
        "chunk_size"@,
        "fillnull_value"@,
        "span"@,
    ];
    let names = seq![
        "summariesonly"@,
        "prestats"@,
        "append"@,
        "fillnull_value"@,
        "span"@,
        "datamodel"@,
        "allow_old_summaries"@,
        "local"@,
        "include_reduced_buckets"@,
        "chunk_size"@,
    ];
    assert forall|name: Text| few.contains(name) implies names.contains(name) && name != "prestats"@
        && name != "append"@ by {
        let i = choose|i: int| 0 <= i < few.len() && few[i] == name;
        assert(names[0] == few[0] && names[6] == few[1] && names[7] == few[2] && names[8] == few[3]
            && names[9] == few[4] && names[3] == few[5] && names[4] == few[6]);
        assert(names.contains(few[i]));
    }
    assert(options_in(of, names));
}

/// The groups of the events that a `tstats` may count are what it may give.
#[verifier::spinoff_prover]
proof fn lemma_tstats_command(
    s: Searched,
    of: Stage,
    tstats: Tstats,
    before: Flow,
    rows: Seq<Record>,
    places: Seq<int>,
    after: Flow,
)
    requires
        of.does == Does::Tstats(tstats),
        told_tstats(of, tstats),
        tstats_reads(s, tstats, option_says(of, "summariesonly"@), rows, places),
        grouped_rows(
            s,
            of_events(),
            rows,
            keyed_cells(s, of, texts_of(tstats.by->0@)),
            texts_of(tstats.by->0@),
            all_asked(tstats.items@),
            How { all: false, once: false, chart: false },
            after,
        ),
    ensures
        command(s, of, true, before, after),
{
    hide(grouped_rows);
    hide(tstats_reads);
    hide(super::meaning::stages::statistics::asked);
    hide(is_plain_item);
    hide(super::counted_said::is_said);
    hide(tstats_has);
    hide(quiet);
    hide(options_in);
    hide(option);
    reveal(told_tstats);
    lemma_parts(of, tstats);
    let (items, by) = (tstats.items@, texts_of(tstats.by->0@));
    let asks = all_asked(items);
    let cols = of_events();
    lemma_lasting(asks);
    lemma_items_said(cols, items, by);
    lemma_quiet(of);
    assert(!by.contains("_time"@)) by {
        if by.contains("_time"@) {
            let i = choose|i: int| 0 <= i < by.len() && by[i] == "_time"@;
            assert(!(super::meaning::known_of(cols, by[i]).kind is Time));
        }
    }
    assert(filling(of) != Some(Seq::<char>::empty()));
    let (a, b) = (tstats_cells(s, by, None, None), cells_of(s, cols, by));
    assert(filling(of) is None ==> a =~= b) by {
        assert forall|row: Record| #[trigger] a(row) == b(row) by {
            assert forall|i: int| 0 <= i < by.len() implies by[i] != "_time"@ by {
                assert(by.contains(by[i]));
            }
            assert(a(row) =~= b(row));
        }
    }
    assert(filling(of) is None ==> a == b);
    assert(keyed_cells(s, of, by) == tstats_cells(s, by, None, filling(of)));
    assert(tstats_command(s, of, tstats, true, before, after));
}

/// A time has a start of a span that is proved.
proof fn lemma_has_start(s: Searched, span: Span, row: Record)
    requires
        told_span(Some(span)),
        one_at(row, "$time"@) is Time,
    ensures
        event_cut(s, Some(span), row) is Some,
{
    assert(span is Fixed || span == Span::Days(1));
}

/// So are those by the start of a span.
#[verifier::spinoff_prover]
proof fn lemma_span_command(
    s: Searched,
    of: Stage,
    tstats: Tstats,
    before: Flow,
    rows: Seq<Record>,
    places: Seq<int>,
    after: Flow,
)
    requires
        of.does == Does::Tstats(tstats),
        told_spans(of, tstats),
        forall|k: int| 0 <= k < s.events.len() ==> one_at(#[trigger] s.events[k], "$time"@) is Time,
        tstats_reads(s, tstats, option_says(of, "summariesonly"@), rows, places),
        grouped_rows(
            s,
            of_events(),
            rows,
            tstats_cells(s, texts_of(tstats.by->0@), Some(span_said(of)), None),
            texts_of(tstats.by->0@),
            all_asked(tstats.items@),
            How { all: false, once: false, chart: false },
            after,
        ),
    ensures
        command(s, of, true, before, after),
{
    hide(grouped_rows);
    hide(tstats_reads);
    hide(super::meaning::stages::statistics::asked);
    hide(is_plain_item);
    hide(super::counted_said::is_said);
    hide(tstats_has);
    hide(quiet);
    hide(options_in);
    hide(option);
    hide(event_cut);
    hide(told_span);
    hide(tstats_cells);
    hide(time_span);
    reveal(told_spans);
    lemma_parts(of, tstats);
    let (items, by) = (tstats.items@, texts_of(tstats.by->0@));
    let asks = all_asked(items);
    lemma_lasting(asks);
    lemma_items_said(of_events(), items, by);
    lemma_quiet(of);
    let span = span_said(of);
    assert(told_span(Some(span))) by {
        reveal(told_span);
    }
    assert forall|k: int| 0 <= k < s.events.len() implies event_cut(
        s,
        Some(span),
        #[trigger] s.events[k],
    ) is Some by {
        lemma_has_start(s, span, s.events[k]);
    }
    assert(tstats_command(s, of, tstats, true, before, after));
}

/// Each table of the events that may be counted is ready to be grouped.
#[verifier::spinoff_prover]
proof fn lemma_ready(whole: Whole, of: Stage, tstats: Tstats)
    requires
        told_tstats(of, tstats),
        forall|g: Ground| #[trigger] (whole.runs)(g) ==> tally_ready(g, whole, of, tstats),
    ensures
        all_few(
            whole,
            keyed_cols(of, tstats),
            texts_of(tstats.by->0@),
            all_asked(tstats.items@),
            keyed_events(whole, of, tstats),
        ),
{
    hide(fill_ready);
    hide(few_texts);
    hide(all_ready);
    hide(rows_reached);
    hide(tstats_reads);
    hide(events_ready);
    let (by, asks) = (texts_of(tstats.by->0@), all_asked(tstats.items@));
    let may = reads_events(whole, of, tstats);
    assert(forall|j: int| 0 <= j < asks.len() ==> !((#[trigger] asks[j]).function is List)) by {
        reveal(told_tstats);
        lemma_has(of, tstats);
        assert forall|j: int| 0 <= j < asks.len() implies !((
        #[trigger] asks[j]).function is List) by {
            assert(tstats_has(asks[j]));
        }
    }
    assert forall|g: Ground, f: Flow| #[trigger] may(g, f) implies few_texts(
        asks_of(g, whole),
        of_events(),
        asks,
        f.rows,
    ) && rows_reached(asks_of(g, whole), of_events(), asks, f.rows) && match filling(of) {
        None => all_ready(asks_of(g, whole), of_events(), by, asks, f.rows),
        Some(v) => fill_ready(asks_of(g, whole), by, asks, f.rows, v),
    } by {
        assert(tally_ready(g, whole, of, tstats));
    }
    if let Some(v) = filling(of) {
        reveal(told_tstats);
        lemma_has(of, tstats);
        lemma_fill_ready(whole, by, asks, v, may);
    }
    assert(lists_settled(whole, of_events(), asks, may));
}

/// The groups of a table are those that `stats` is proved of.
#[verifier::spinoff_prover]
proof fn lemma_grouped(
    me: Lowering,
    from: Table,
    to: Table,
    by: Seq<Text>,
    asks: Seq<super::meaning::stages::statistics::Asked>,
    keys: Seq<Term>,
    terms: Seq<Given>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        from.order is By,
        told_groups(cols_of(from), by, asks),
        grouped_as(me, from, to, by, asks, keys, terms),
        flows(me, from, may),
        all_few(me.whole(), cols_of(from), by, asks, may),
    ensures
        flows(me, to, groups_of(me.whole(), cols_of(from), by, asks, may)),
{
    hide(grouped_cols);
    hide(super::counted_flow::asks_read);
    hide(super::counted_flow::is_groups);
    hide(told_groups);
    hide(cols_of);
    hide(all_few);
    hide(groups_of);
    hide(super::counted_flow::runs_by);
    lemma_groups_flow(me, from, to, by, asks, keys, terms, may);
}

/// A table of the groups is one that the command may give.
#[verifier::spinoff_prover]
proof fn lemma_one_tally(whole: Whole, of: Stage, tstats: Tstats, g: Ground, f: Flow)
    requires
        of.does == Does::Tstats(tstats),
        told_tstats(of, tstats),
        groups_of(
            whole,
            keyed_cols(of, tstats),
            texts_of(tstats.by->0@),
            all_asked(tstats.items@),
            keyed_events(whole, of, tstats),
        )(g, f),
    ensures
        tallies(whole, of)(g, f),
{
    hide(command);
    hide(grouped_rows);
    hide(tstats_reads);
    hide(all_asked);
    hide(refill_row);
    hide(told_groups);
    hide(tstats_has);
    hide(super::counted_flow::are_shaped);
    let (s, cols) = (asks_of(g, whole), keyed_cols(of, tstats));
    let (by, asks) = (texts_of(tstats.by->0@), all_asked(tstats.items@));
    let may = keyed_events(whole, of, tstats);
    let had = choose|had: Flow| #[trigger]
        may(g, had) && had.cols == cols && grouped_rows(
            s,
            cols,
            had.rows,
            cells_of(s, cols, by),
            by,
            asks,
            How { all: false, once: false, chart: false },
            f,
        );
    let how = How { all: false, once: false, chart: false };
    let first = match filling(of) {
        None => had,
        Some(v) => {
            let events = reads_events(whole, of, tstats);
            let was = choose|was: Flow| #[trigger]
                events(g, was) && was.cols == of_events() && had.cols == cols && had.rows.len()
                    == was.rows.len() && forall|i: int|
                    0 <= i < had.rows.len() ==> refill_row(
                        by,
                        v,
                        was.rows[i],
                        #[trigger] had.rows[i],
                    );
            assert(told_groups(of_events(), by, asks) && reads_no_key(by, asks) && forall|j: int|
                0 <= j < asks.len() ==> tstats_has(#[trigger] asks[j])) by {
                reveal(told_tstats);
                lemma_has(of, tstats);
            }
            lemma_fill_groups(s, by, asks, v, was.rows, had.rows, f);
            was
        },
    };
    assert(grouped_rows(s, of_events(), first.rows, keyed_cells(s, of, by), by, asks, how, f));
    let places = choose|places: Seq<int>| #[trigger]
        tstats_reads(s, tstats, option_says(of, "summariesonly"@), first.rows, places);
    assert forall|before: Flow| #[trigger] command(s, of, true, before, f) by {
        lemma_tstats_command(s, of, tstats, before, first.rows, places, f);
    }
}

/// What is said of the groups is said of the table that is grouped.
#[verifier::spinoff_prover]
proof fn lemma_keyed_told(of: Stage, tstats: Tstats)
    requires
        told_tstats(of, tstats),
    ensures
        told_groups(keyed_cols(of, tstats), texts_of(tstats.by->0@), all_asked(tstats.items@)),
{
    hide(told_groups);
    hide(grouped_cols);
    hide(tstats_has);
    reveal(told_tstats);
    lemma_has(of, tstats);
    if filling(of) is Some {
        lemma_filled_groups(texts_of(tstats.by->0@), all_asked(tstats.items@), of_events());
    }
}

/// The table of the groups is what the stage promises.
#[verifier::spinoff_prover]
proof fn lemma_tallies(
    me: Lowering,
    from: Table,
    to: Table,
    of: Stage,
    tstats: Tstats,
    keys: Seq<Term>,
    terms: Seq<Given>,
)
    requires
        of.does == Does::Tstats(tstats),
        told_tstats(of, tstats),
        cols_of(from) == keyed_cols(of, tstats),
        from.order is By,
        grouped_as(me, from, to, texts_of(tstats.by->0@), all_asked(tstats.items@), keys, terms),
        forall|g: Ground| #[trigger]
            (me.whole().runs)(g) ==> tally_ready(g, me.whole(), of, tstats),
        flows(me, from, keyed_events(me.whole(), of, tstats)),
    ensures
        flows(me, to, tallies(me.whole(), of)),
{
    hide(all_few);
    hide(command);
    hide(grouped_rows);
    hide(tstats_reads);
    hide(grouped_cols);
    hide(told_groups);
    hide(tally_ready);
    hide(grouped_as);
    hide(cols_of);
    hide(all_asked);
    hide(rows_in);
    hide(groups_of);
    hide(tallies);
    hide(keyed_events);
    hide(keyed_cols);
    let (whole, cols) = (me.whole(), keyed_cols(of, tstats));
    let (by, asks) = (texts_of(tstats.by->0@), all_asked(tstats.items@));
    let may = keyed_events(whole, of, tstats);
    lemma_ready(whole, of, tstats);
    lemma_keyed_told(of, tstats);
    lemma_grouped(me, from, to, by, asks, keys, terms, may);
    let (less, more) = (groups_of(whole, cols, by, asks, may), tallies(whole, of));
    assert forall|g: Ground, f: Flow| #[trigger]
        less(g, f) && f.cols == cols_of(to) && rows_in(g, whole, f) implies more(g, f) by {
        lemma_one_tally(whole, of, tstats, g, f);
    }
    lemma_wider_flow(me, to, less, more);
}

/// The rows of the events that are counted have their times.
#[verifier::spinoff_prover]
proof fn lemma_events_timed(whole: Whole, of: Stage, tstats: Tstats)
    ensures
        have_times(reads_events(whole, of, tstats)),
        forall|g: Ground, k: int|
            0 <= k < asks_of(g, whole).events.len() ==> one_at(
                #[trigger] asks_of(g, whole).events[k],
                "$time"@,
            ) is Time,
{
    hide(tstats_counts);
    assert forall|g: Ground, k: int| 0 <= k < asks_of(g, whole).events.len() implies one_at(
        #[trigger] asks_of(g, whole).events[k],
        "$time"@,
    ) is Time by {
        assert(asks_of(g, whole).events[k] == event_row(g.run.events[k]));
        lemma_event_cells(g.run.events[k]);
    }
    let may = reads_events(whole, of, tstats);
    assert forall|g: Ground, f: Flow, i: int|
        #![trigger may(g, f), f.rows[i]]
        may(g, f) && 0 <= i < f.rows.len() implies one_at(f.rows[i], "$time"@) is Time by {
        let s = asks_of(g, whole);
        let places = choose|places: Seq<int>| #[trigger]
            tstats_reads(s, tstats, option_says(of, "summariesonly"@), f.rows, places);
        assert(same_row(of_events(), f.rows[i], s.events[places[i]]));
        assert(one_at(s.events[places[i]], "$time"@) is Time);
    }
}

/// A table of the groups by the start is one that the command may give.
#[verifier::spinoff_prover]
proof fn lemma_one_span(whole: Whole, of: Stage, tstats: Tstats, g: Ground, f: Flow)
    requires
        of.does == Does::Tstats(tstats),
        told_spans(of, tstats),
        hours_of(
            whole,
            cut_cols(),
            texts_of(tstats.by->0@),
            all_asked(tstats.items@),
            cut_events(whole, span_said(of), reads_events(whole, of, tstats)),
        )(g, f),
    ensures
        tallies(whole, of)(g, f),
{
    hide(command);
    hide(grouped_rows);
    hide(tstats_reads);
    hide(all_asked);
    hide(tstats_has);
    hide(cut_events);
    hide(cut_cols);
    hide(hours_of);
    hide(tstats_cells);
    hide(have_times);
    hide(told_cut);
    let s = asks_of(g, whole);
    let (by, asks) = (texts_of(tstats.by->0@), all_asked(tstats.items@));
    let may = reads_events(whole, of, tstats);
    assert(told_cut(by, asks) && told_span(Some(span_said(of))) && forall|j: int|
        0 <= j < asks.len() ==> tstats_has(#[trigger] asks[j])) by {
        reveal(told_spans);
        lemma_has(of, tstats);
    }
    lemma_events_timed(whole, of, tstats);
    let was = lemma_cut_groups(g, whole, by, span_said(of), asks, may, f);
    let places = choose|places: Seq<int>| #[trigger]
        tstats_reads(s, tstats, option_says(of, "summariesonly"@), was.rows, places);
    assert forall|before: Flow| #[trigger] command(s, of, true, before, f) by {
        lemma_span_command(s, of, tstats, before, was.rows, places, f);
    }
}

/// The events that may be counted are ready to be grouped by the start.
#[verifier::spinoff_prover]
proof fn lemma_spans_reached(whole: Whole, of: Stage, tstats: Tstats)
    requires
        forall|g: Ground| #[trigger] (whole.runs)(g) ==> spans_ready(g, whole, of, tstats),
    ensures
        spans_reached(
            whole,
            texts_of(tstats.by->0@),
            span_said(of),
            all_asked(tstats.items@),
            reads_events(whole, of, tstats),
        ),
{
    hide(reads_ready);
    hide(span_ready);
    hide(tstats_reads);
    hide(all_asked);
    let may = reads_events(whole, of, tstats);
    assert forall|g: Ground, f: Flow| #[trigger] may(g, f) implies f.cols == of_events()
        && span_ready(
        asks_of(g, whole),
        texts_of(tstats.by->0@),
        span_said(of),
        all_asked(tstats.items@),
        f.rows,
    ) by {
        assert(spans_ready(g, whole, of, tstats));
    }
}

/// What the groups by the start give.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_span_flow(
    me: Lowering,
    from: Table,
    to: Table,
    of: Stage,
    tstats: Tstats,
    keys: Seq<Term>,
    terms: Seq<Given>,
)
    requires
        of.does == Does::Tstats(tstats),
        told_spans(of, tstats),
        cols_of(from) == cut_cols(),
        from.order is By,
        forall|g: Ground| #[trigger]
            (me.whole().runs)(g) ==> spans_ready(g, me.whole(), of, tstats),
        flows(
            me,
            from,
            cut_events(me.whole(), span_said(of), reads_events(me.whole(), of, tstats)),
        ),
        clocked_as(me, from, to, texts_of(tstats.by->0@), all_asked(tstats.items@), keys, terms),
    ensures
        flows(me, to, tallies(me.whole(), of)),
{
    hide(command);
    hide(grouped_rows);
    hide(tstats_reads);
    hide(all_asked);
    hide(tstats_has);
    hide(cut_events);
    hide(cut_cols);
    hide(cols_of);
    hide(hours_of);
    hide(have_times);
    hide(told_cut);
    hide(spans_ready);
    hide(reads_events);
    hide(spans_reached);
    hide(tallies);
    hide(rows_in);
    hide(clocked_cols);
    hide(super::counted_flow::asks_read);
    hide(super::counted_flow::is_groups);
    hide(super::counted_flow::runs_by);
    hide(super::counted_hours::reads_key);
    hide(super::counted_said::keyed_groups);
    hide(super::counted_flow::all_few);
    hide(super::counted_hours::all_stand);
    let whole = me.whole();
    let (by, asks) = (texts_of(tstats.by->0@), all_asked(tstats.items@));
    let (span, may) = (span_said(of), reads_events(whole, of, tstats));
    let more = cut_events(whole, span, may);
    assert(told_cut(by, asks) && told_span(Some(span)) && forall|j: int|
        0 <= j < asks.len() ==> tstats_has(#[trigger] asks[j])) by {
        reveal(told_spans);
        lemma_has(of, tstats);
    }
    assert(by.len() > 0) by {
        reveal(told_cut);
    }
    lemma_events_timed(whole, of, tstats);
    lemma_spans_reached(whole, of, tstats);
    lemma_cut_ready(whole, by, span, asks, may);
    lemma_cut_cols(by, asks, cols_of(to));
    lemma_hours_flow(me, from, to, by, asks, keys, terms, more);
    let less = hours_of(whole, cut_cols(), by, asks, more);
    assert forall|g: Ground, f: Flow| #[trigger]
        less(g, f) && f.cols == cols_of(to) && rows_in(g, whole, f) implies tallies(whole, of)(
        g,
        f,
    ) by {
        lemma_one_span(whole, of, tstats, g, f);
    }
    lemma_wider_flow(me, to, less, tallies(whole, of));
}

/// The events that are read are in reach of the span.
#[verifier::spinoff_prover]
proof fn lemma_span_reached(was: Lowering, mid: Lowering, read: Table, of: Stage, tstats: Tstats)
    requires
        read_so(was, mid, read, of, tstats),
        forall|g: Ground| #[trigger]
            (was.whole().runs)(g) ==> spans_ready(g, was.whole(), of, tstats),
    ensures
        flows(mid, read, reads_events(was.whole(), of, tstats)),
        forall|g: Ground, f: Flow, i: int|
            #![trigger reads_events(was.whole(), of, tstats)(g, f), f.rows[i]]
            reads_events(was.whole(), of, tstats)(g, f) && 0 <= i < f.rows.len() ==> cut_reached(
                asks_of(g, was.whole()),
                of_events(),
                span_said(of),
                f.rows[i],
            ),
{
    hide(Lowering::whole);
    hide(Lowering::elements);
    hide(reads_ready);
    hide(tstats_reads);
    hide(cols_of);
    hide(cut_reached);
    hide(all_asked);
    hide(few_texts);
    hide(tstats_cells);
    hide(super::tallied_span::starts_stand);
    let whole = was.whole();
    let may = reads_events(whole, of, tstats);
    assert forall|g: Ground| #[trigger] (whole.runs)(g) implies reads_ready(
        g,
        whole,
        of,
        tstats,
    ) by {
        assert(spans_ready(g, whole, of, tstats));
    }
    assert forall|g: Ground, f: Flow, i: int|
        #![trigger may(g, f), f.rows[i]]
        may(g, f) && 0 <= i < f.rows.len() implies cut_reached(
        asks_of(g, whole),
        of_events(),
        span_said(of),
        f.rows[i],
    ) by {
        assert(spans_ready(g, whole, of, tstats));
    }
}

/// What the table of the groups by the start promises.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_last_span(
    was: Lowering,
    mid: Lowering,
    me: Lowering,
    read: Table,
    from: Table,
    to: Table,
    of: Stage,
    tstats: Tstats,
)
    requires
        of.does == Does::Tstats(tstats),
        told_spans(of, tstats),
        read_so(was, mid, read, of, tstats),
        cols_of(from) == cut_cols(),
        read.order is By ==> from.order is By,
        forall|may: spec_fn(Ground, Flow) -> bool|
            #![trigger flows(mid, read, may)]
            flows(mid, read, may) && (forall|g: Ground, f: Flow, i: int|
                #![trigger may(g, f), f.rows[i]]
                may(g, f) && 0 <= i < f.rows.len() ==> cut_reached(
                    asks_of(g, mid.whole()),
                    of_events(),
                    span_said(of),
                    f.rows[i],
                )) ==> flows(mid, from, cut_events(mid.whole(), span_said(of), may)),
        me.stays_but_aside(mid),
        cut_free(me, mid) ==> exists|keys: Seq<Term>, terms: Seq<Given>| #[trigger]
            clocked_as(
                me,
                from,
                to,
                texts_of(tstats.by->0@),
                all_asked(tstats.items@),
                keys,
                terms,
            ),
    ensures
        spanned_so(was, me, to, of, tstats),
{
    hide(Lowering::stays_but_aside);
    hide(Lowering::whole);
    hide(Lowering::elements);
    hide(reads_events);
    hide(cut_events);
    hide(cut_cols);
    hide(tallies);
    hide(cols_of);
    hide(clocked_cols);
    hide(cut_reached);
    hide(all_asked);
    hide(span_said);
    hide(sets_out);
    hide(spans_ready);
    hide(clocked_as);
    hide(tstats_has);
    hide(told_cut);
    hide(grouped_rows);
    hide(read_so);
    let whole = was.whole();
    assert(goes_on(mid, was) && read.order is By && mid.whole() == whole) by {
        reveal(read_so);
    }
    lemma_last_goes(was, mid, me);
    if cut_free(me, was) {
        let (by, asks) = (texts_of(tstats.by->0@), all_asked(tstats.items@));
        let (keys, terms) = choose|keys: Seq<Term>, terms: Seq<Given>| #[trigger]
            clocked_as(me, from, to, by, asks, keys, terms);
        assert(told_cut(by, asks) && forall|j: int|
            0 <= j < asks.len() ==> tstats_has(#[trigger] asks[j])) by {
            reveal(told_spans);
            lemma_has(of, tstats);
        }
        assert(clocked_cols(cut_cols(), by, asks, cols_of(to))) by {
            reveal(clocked_as);
        }
        lemma_cut_cols(by, asks, cols_of(to));
        if forall|g: Ground| #[trigger] (whole.runs)(g) ==> spans_ready(g, whole, of, tstats) {
            let may = reads_events(whole, of, tstats);
            assert(flows(mid, from, cut_events(whole, span_said(of), may))) by {
                lemma_span_reached(was, mid, read, of, tstats);
            }
            let more = cut_events(whole, span_said(of), may);
            lemma_flows_on(me, mid, from, more);
            lemma_span_flow(me, from, to, of, tstats, keys, terms);
        }
    }
}

/// What the terms within a condition note is what they set of the window.
proof fn lemma_noted_all(of: Search, had: Seq<(String, bool)>, now: Seq<(String, bool)>)
    requires
        had.len() == 0,
        match of.terms {
            Some(asked) => noted(now) == noted(had) + terms::inside_setters(asked),
            None => now == had,
        },
    ensures
        noted(now) == inside_values(of),
{
    assert(noted(now) =~= inside_values(of));
}

/// The columns of the groups.
#[verifier::spinoff_prover]
proof fn lemma_its_columns(
    me: Lowering,
    from: Table,
    to: Table,
    of: Stage,
    tstats: Tstats,
    keys: Seq<Term>,
    terms: Seq<Given>,
)
    requires
        told_tstats(of, tstats),
        cols_of(from) == keyed_cols(of, tstats),
        grouped_as(me, from, to, texts_of(tstats.by->0@), all_asked(tstats.items@), keys, terms),
    ensures
        grouped_cols(of_events(), texts_of(tstats.by->0@), all_asked(tstats.items@), cols_of(to)),
        to.order is By,
{
    hide(grouped_cols);
    hide(told_groups);
    reveal(told_tstats);
    lemma_has(of, tstats);
    if filling(of) is Some {
        lemma_filled_groups(texts_of(tstats.by->0@), all_asked(tstats.items@), cols_of(to));
    }
}

/// What the groups give, for a lowering that goes on from the one that read the events.
#[verifier::spinoff_prover]
proof fn lemma_last_flow(
    mid: Lowering,
    me: Lowering,
    from: Table,
    to: Table,
    of: Stage,
    tstats: Tstats,
    keys: Seq<Term>,
    terms: Seq<Given>,
)
    requires
        of.does == Does::Tstats(tstats),
        told_tstats(of, tstats),
        goes_on(me, mid),
        me.whole() == mid.whole(),
        cols_of(from) == keyed_cols(of, tstats),
        from.order is By,
        forall|g: Ground| #[trigger]
            (mid.whole().runs)(g) ==> tally_ready(g, mid.whole(), of, tstats),
        flows(mid, from, keyed_events(mid.whole(), of, tstats)),
        grouped_as(me, from, to, texts_of(tstats.by->0@), all_asked(tstats.items@), keys, terms),
    ensures
        flows(me, to, tallies(mid.whole(), of)),
{
    hide(tally_ready);
    hide(keyed_events);
    hide(tallies);
    hide(cols_of);
    hide(all_asked);
    hide(grouped_as);
    lemma_flows_on(me, mid, from, keyed_events(mid.whole(), of, tstats));
    lemma_tallies(me, from, to, of, tstats, keys, terms);
}

/// The lowering goes on through the groups.
#[verifier::spinoff_prover]
proof fn lemma_last_goes(was: Lowering, mid: Lowering, me: Lowering)
    requires
        goes_on(mid, was),
        me.stays_but_aside(mid),
    ensures
        goes_on(me, mid),
        goes_on(me, was),
        me.whole() == mid.whole(),
        cut_free(me, was) ==> cut_free(me, mid),
{
    lemma_aside_goes_on(me, mid);
    lemma_goes_on_after(me, mid, was);
    lemma_goes_on_same(me, mid);
}

/// What the table of the groups promises.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_last(
    was: Lowering,
    mid: Lowering,
    me: Lowering,
    from: Table,
    to: Table,
    of: Stage,
    tstats: Tstats,
)
    requires
        of.does == Does::Tstats(tstats),
        told_tstats(of, tstats),
        keyed_so(was, mid, from, of, tstats),
        me.stays_but_aside(mid),
        cut_free(me, mid) ==> exists|keys: Seq<Term>, terms: Seq<Given>| #[trigger]
            grouped_as(
                me,
                from,
                to,
                texts_of(tstats.by->0@),
                all_asked(tstats.items@),
                keys,
                terms,
            ),
    ensures
        tallied_so(was, me, to, of, tstats),
{
    hide(Lowering::stays_but_aside);
    hide(Lowering::whole);
    hide(Lowering::elements);
    hide(tally_ready);
    hide(keyed_events);
    hide(tallies);
    hide(cols_of);
    hide(grouped_as);
    hide(grouped_cols);
    hide(all_asked);
    let whole = was.whole();
    lemma_last_goes(was, mid, me);
    if cut_free(me, was) {
        let (keys, terms) = choose|keys: Seq<Term>, terms: Seq<Given>| #[trigger]
            grouped_as(
                me,
                from,
                to,
                texts_of(tstats.by->0@),
                all_asked(tstats.items@),
                keys,
                terms,
            );
        lemma_its_columns(me, from, to, of, tstats, keys, terms);
        if forall|g: Ground| #[trigger] (whole.runs)(g) ==> tally_ready(g, whole, of, tstats) {
            lemma_last_flow(mid, me, from, to, of, tstats, keys, terms);
        }
    }
}

} // verus!

/// Whether a condition holds no subsearch, and each of its comparisons with a word of the window
/// is marked as one.
#[verus_spec(r =>
    ensures
        r == (no_rows(*of) && reader_marks(*of)),
    decreases *of,
)]
fn sets_known(of: &Asked) -> bool {
    match &of.asks {
        Asks::All(parts) | Asks::Any(parts) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= parts@.len(),
                    of.asks == Asks::All(*parts) || of.asks == Asks::Any(*parts),
                    forall|k: int| 0 <= k < i ==> no_rows(#[trigger] parts@[k]) && reader_marks(parts@[k]),
                decreases parts@.len() - i,
            ))]
            while i < parts.len() {
                proof! { lemma_smaller(*of, i as int); }
                if !sets_known(&parts[i]) {
                    return false;
                }
                i += 1;
            }
            true
        }
        Asks::Not(part) => sets_known(part),
        Asks::Compare(c) => match &c.field {
            Some(name) => !is_when(name) || c.is_time,
            None => true,
        },
        Asks::Rows(..) => false,
        _ => true,
    }
}

/// Whether each option only says how the command runs, and whether it asks for what is summarised
/// alone.
#[verus_spec(r =>
    ensures
        r is Some <==> quiet(*of),
        r matches Some(some) ==> some == option_says(*of, "summariesonly"@),
)]
fn summaries(of: &Stage) -> Option<bool> {
    let all = of.options.as_slice();
    let mut some = false;
    let mut i = 0;
    proof! {
        letters!["summariesonly" "allow_old_summaries" "local" "include_reduced_buckets" "chunk_size" "fillnull_value" "span"];
    }
    proof_decl! {
        let ghost few = seq!["summariesonly"@, "allow_old_summaries"@, "local"@, "include_reduced_buckets"@, "chunk_size"@, "fillnull_value"@, "span"@];
    }
    proof! {
        assert(few[0] == "summariesonly"@ && few[1] == "allow_old_summaries"@ && few[2] == "local"@ && few[3] == "include_reduced_buckets"@ && few[4] == "chunk_size"@ && few[5] == "fillnull_value"@ && few[6] == "span"@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == of.options@,
            few == seq!["summariesonly"@, "allow_old_summaries"@, "local"@, "include_reduced_buckets"@, "chunk_size"@, "fillnull_value"@, "span"@],
            forall|k: int| 0 <= k < i ==> {
                let o = #[trigger] all@[k];
                &&& !o.joins && few.contains(o.name@)
                &&& o.name@ != "chunk_size"@ && o.name@ != "fillnull_value"@ && o.name@ != "span"@ ==> flag(o.value@) is Some
                &&& forall|j: int| 0 <= j < k ==> all@[j].name@ != o.name@
            },
            some == exists|k: int| 0 <= k < i && (#[trigger] all@[k]).name@ == "summariesonly"@ && flag(all@[k].value@) == Some(true),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let one = &all[i];
        proof! { assert(of.options@[i as int] == all@[i as int]); }
        let name = one.name.as_str();
        let says = flagged(&one.value);
        let is_some = name == "summariesonly";
        let known = is_some
            || name == "allow_old_summaries"
            || name == "local"
            || name == "include_reduced_buckets";
        if one.joins
            || !(known || name == "chunk_size" || name == "fillnull_value" || name == "span")
            || (known && says.is_none())
        {
            return None;
        }
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= i < all@.len(),
                all@ == of.options@,
                name@ == all@[i as int].name@,
                forall|k: int| 0 <= k < j ==> (#[trigger] all@[k]).name@ != name@,
            decreases i - j,
        ))]
        while j < i {
            if all[j].name.as_str() == name {
                proof! { assert(of.options@[i as int] == all@[i as int] && of.options@[j as int].name@ == name@); }
                return None;
            }
            j += 1;
        }
        if is_some {
            some = says == Some(true);
        }
        i += 1;
    }
    proof! {
        assert forall|k: int| 0 <= k < of.options@.len() implies {
            let o = #[trigger] of.options@[k];
            &&& !o.joins && few.contains(o.name@)
            &&& forall|j: int| 0 <= j < of.options@.len() && j != k ==> of.options@[j].name@ != o.name@
            &&& o.name@ != "chunk_size"@ && o.name@ != "fillnull_value"@ && o.name@ != "span"@ ==> flag(o.value@) is Some
        } by {
            assert(all@[k] == of.options@[k]);
            assert forall|j: int| 0 <= j < of.options@.len() && j != k implies of.options@[j].name@ != of.options@[k].name@ by {
                assert(all@[j] == of.options@[j]);
            }
        }
        assert(quiet(*of));
    }
    Some(some)
}

/// What an option is given, where it is written.
#[verus_spec(r =>
    requires
        quiet(*of),
    ensures
        match r {
            Some(v) => option(*of, wanted@) == Some(v@),
            None => option(*of, wanted@) is None,
        },
)]
fn value_of<'a>(of: &'a Stage, wanted: &str) -> Option<&'a str> {
    let all = of.options.as_slice();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == of.options@,
            quiet(*of),
            forall|k: int| 0 <= k < i ==> (#[trigger] of.options@[k]).name@ != wanted@,
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof! { assert(of.options@[i as int] == all@[i as int]); }
        if all[i].name.as_str() == wanted {
            proof! {
                let k = choose|k: int| 0 <= k < of.options@.len() && (#[trigger] of.options@[k]).name@ == wanted@;
                assert(k == i);
            }
            return Some(all[i].value.as_str());
        }
        i += 1;
    }
    None
}

/// Whether no aggregate reads a key.
#[verus_spec(r =>
    ensures
        r == reads_no_key(texts_of(names@), asked_all(asks@)),
)]
fn skips_keys(names: &[String], asks: &[Counting<'_>]) -> bool {
    let mut i = 0;
    proof_decl! { let ghost by = texts_of(names@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= asks@.len(),
            by == texts_of(names@),
            forall|k: int| 0 <= k < i ==> ((#[trigger] asked_all(asks@)[k]).of matches Of::Field(name) ==> !by.contains(name)),
        decreases asks@.len() - i,
    ))]
    while i < asks.len() {
        proof! { assert(asked_all(asks@)[i as int] == asks@[i as int].asked()); }
        if let What::Field(_, name) = asks[i].of {
            let mut j = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    j <= names@.len(),
                    by == texts_of(names@),
                    i < asks@.len(),
                    asked_all(asks@)[i as int].of == Of::Field(name@),
                    forall|k: int| 0 <= k < j ==> #[trigger] by[k] != name@,
                decreases names@.len() - j,
            ))]
            while j < names.len() {
                proof! { assert(by[j as int] == names@[j as int]@); }
                if names[j].as_str() == name {
                    proof! { assert(by.contains(name@)); }
                    return false;
                }
                j += 1;
            }
        }
        i += 1;
    }
    true
}

/// Whether an aggregate goes by the time of the rows.
#[verus_spec(r => ensures r == goes_by_time(asked_all(asks@)))]
fn reads_times(asks: &[Counting<'_>]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= asks@.len(),
            forall|k: int| 0 <= k < i ==> !super::tallied_fill::is_timed_by((#[trigger] asked_all(asks@)[k]).function),
        decreases asks@.len() - i,
    ))]
    while i < asks.len() {
        proof! { assert(asked_all(asks@)[i as int] == asks@[i as int].asked()); }
        if matches!(asks[i].word, Counted::Earliest | Counted::Latest) {
            return true;
        }
        i += 1;
    }
    false
}

/// What an option's value says.
#[verus_spec(r => ensures r == flag(value@))]
pub(super) fn flagged(value: &str) -> Option<bool> {
    if value == "t" || value == "true" || value == "1" {
        Some(true)
    } else if value == "f" || value == "false" || value == "0" {
        Some(false)
    } else {
        None
    }
}

/// Whether `tstats` has each aggregate.
#[verus_spec(r => ensures r <==> forall|i: int| 0 <= i < asks@.len() ==> tstats_has(#[trigger] asked_all(asks@)[i]))]
fn has_each(asks: &[Counting<'_>]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= asks@.len(),
            forall|k: int| 0 <= k < i ==> tstats_has(#[trigger] asked_all(asks@)[k]),
        decreases asks@.len() - i,
    ))]
    while i < asks.len() {
        let one = &asks[i];
        proof! { assert(asked_all(asks@)[i as int] == one.asked()); }
        let has = match one.of {
            What::Rows => !matches!(one.word, Counted::List),
            What::Field(_, name) => {
                if name == "_time" {
                    matches!(
                        one.word,
                        Counted::Count
                            | Counted::Least
                            | Counted::Greatest
                            | Counted::Range
                            | Counted::Earliest
                            | Counted::Latest
                    )
                } else {
                    !matches!(one.word, Counted::List)
                }
            }
            What::If(_) => false,
        };
        if !has {
            return false;
        }
        i += 1;
    }
    true
}

/// The events that a `tstats` reads: those in its window, that are summarised where it asks for
/// those alone, that its terms hold of.
#[verus_spec(r =>
    requires
        !(tstats.source is Other),
        is_one(source_of(*tstats)),
        told_first(*search),
        is_written(*search, *tstats),
        is_source(table, source_of(*tstats)),
        table.arrival && !table.closed && table.columns.known() == Map::<Text, super::table::Column>::empty(),
        super::windowed::plain_source(table.plan.formal()),
        some == option_says(*of, "summariesonly"@),
        old(me).elements() == Map::<Text, Text>::empty(),
    ensures
        sets_out(*old(me)) ==> read_so(*old(me), *final(me), r, *of, *tstats),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        unused_variables,
        clippy::manual_map,
        reason = "the proof names them, and Verus has no contract for `map`"
    )
)]
fn events(
    me: &mut Lowering,
    of: &Stage,
    tstats: &Tstats,
    search: &Search,
    some: bool,
    table: Table,
) -> Table {
    proof_decl! { let ghost was = *me; }
    me.timed.clear();
    me.loose = false;
    proof_decl! { let ghost (base, asked) = (table, *me); }
    let test = match &search.terms {
        Some(terms) => Some(me.search_test(terms, &table)),
        None => None,
    };
    proof_decl! { let ghost (told, mid) = (test, *me); }
    proof! {
        lemma_grown_flags(asked, asked);
        lemma_grown_goes_on(mid, asked);
        lemma_goes_on_same(mid, asked);
        lemma_noted_all(*search, asked.timed@, mid.timed@);
    }
    let table = me.window(table, search, true);
    proof_decl! { let ghost read = table; }
    let table = if some {
        // What is summarised lags behind what is indexed, by nobody's rule.
        let mut summarised = Boxed::new("summariesonly", Why::Closed, vec![Argument::Row]);
        summarised.same_answer = Some(Repeats::Run);
        proof_decl! { let ghost asked = summarised; }
        let test = me.unsure(summarised);
        let table = table.filtered(test);
        proof! {
            assert forall|p: means::Plan| #[trigger] says_plan(table.plan.formal(), p) implies (p matches means::Plan::Filter { input, condition } && asks_summaries(condition) && says_plan(read.plan.formal(), *input)) by {
                let condition = p->Filter_condition;
                assert(says(test.formal(), condition));
                let call = condition->Truth_0->Opaque_0;
                assert(asked.args@[0] == Argument::Row);
                assert(call.args =~= seq![means::Argument::Row]);
            }
        }
        table
    } else {
        table
    };
    let to = match test {
        Some(test) => table.filtered(test),
        None => table,
    };
    proof! {
        if sets_out(was) {
            lemma_reads(was, asked, mid, *me, base, read, to, *of, *tstats, *search, told);
        }
    }
    to
}

/// Whether the keys, the aggregates and what is asked of the keys are proved, of the events.
#[verus_spec(r =>
    requires
        cols_of(*table) == of_events(),
        asked_all(asks@) == all_asked(tstats.items@),
        tstats.by matches Some(by) && by@ == names@,
        match fill { Some(v) => filling(*of) == Some(v@), None => filling(*of) is None },
        match span { Some(v) => spanning(*of) == Some(v@), None => spanning(*of) is None },
    ensures
        !r ==> !told_tstats(*of, *tstats) && !told_spans(*of, *tstats),
        r && span is Some ==> told_span(time_span(span->0@)),
)]
#[expect(clippy::too_many_arguments, reason = "the parts of one command")]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the proof names them")
)]
fn is_fitting(
    me: &Lowering,
    of: &Stage,
    tstats: &Tstats,
    names: &[String],
    asks: &[Counting<'_>],
    table: &Table,
    fill: Option<&str>,
    span: Option<&str>,
) -> bool {
    proof! {
        reveal(told_tstats);
        reveal(told_spans);
        if told_parts(*of, *tstats) {
            lemma_parts(*of, *tstats);
        }
    }
    if !are_keys(names, table, span.is_some())
        || !are_asks(asks, names, table, false)
        || !has_each(asks)
    {
        return false;
    }
    match (fill, span) {
        (None, None) => true,
        (Some(text), None) => !super::time::characters(text).is_empty() && skips_keys(names, asks),
        (None, Some(text)) => {
            among(names, "_time")
                && !among(names, "_indextime")
                && skips_keys(names, asks)
                && !reads_times(asks)
                && super::tallied_span::is_proved(me, text)
        }
        (Some(_), Some(_)) => false,
    }
}

/// The groups of the events by the start of the span that each one's time is in.
#[verus_spec(r =>
    requires
        told_span(time_span(span@)),
        spanning(*of) == Some(span@),
        are_fit(asks@),
        asked_all(asks@) == all_asked(tstats.items@),
        tstats.by matches Some(by) && by@ == names@,
    ensures
        final(me).stays_but_aside(*old(me)),
        of.does == Does::Tstats(*tstats) && told_spans(*of, *tstats) ==> forall|was: Lowering| #[trigger]
            read_so(was, *old(me), table, *of, *tstats) ==> spanned_so(was, *final(me), r, *of, *tstats),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the proof names them")
)]
fn by_start(
    me: &mut Lowering,
    of: &Stage,
    tstats: &Tstats,
    names: &[String],
    asks: &[Counting<'_>],
    span: &str,
    table: Table,
) -> Table {
    proof_decl! { let ghost (found, mid) = (table, *me); }
    let table = super::tallied_span::with_start(me, span, table);
    proof_decl! { let ghost read = table; }
    let tests = tests(me, asks, &table);
    let to = grouped(me, names, asks, &tests, table);
    proof! {
        if of.does == Does::Tstats(*tstats) && told_spans(*of, *tstats) {
            let (by, all) = (texts_of(names@), asked_all(asks@));
            assert(told_cut(by, all) && forall|j: int| 0 <= j < all.len() ==> tstats_has(#[trigger] all[j])) by {
                reveal(told_spans);
                lemma_has(*of, *tstats);
            }
            lemma_cut_cols(by, all, cols_of(to));
            assert forall|was: Lowering| #[trigger] read_so(was, mid, found, *of, *tstats) implies spanned_so(was, *me, to, *of, *tstats) by {
                lemma_last_span(was, mid, *me, found, read, to, *of, *tstats);
            }
        }
    }
    to
}

/// `tstats` of what is proved.
#[verus_spec(r =>
    ensures
        match r {
            Some(to) => of.does == Does::Tstats(*tstats) ==> tallied_so(*old(me), *final(me), to, *of, *tstats) && spanned_so(*old(me), *final(me), to, *of, *tstats),
            None => *final(me) == *old(me) && !(sets_out(*old(me)) && (told_tstats(*of, *tstats) || told_spans(*of, *tstats))),
        },
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::question_mark, reason = "Verus has no `?`")
)]
pub(super) fn tallied(me: &mut Lowering, of: &Stage, tstats: &Tstats) -> Option<Table> {
    proof! {
        lemma_which(*of, *tstats);
        if told_parts(*of, *tstats) {
            lemma_parts(*of, *tstats);
        }
    }
    let Some(some) = summaries(of) else {
        return None;
    };
    let Some(names) = &tstats.by else {
        return None;
    };
    let name = match &tstats.source {
        Source::Events => "events".to_owned(),
        Source::Model(model) => model.clone(),
        Source::Other => return None,
    };
    let none = Search {
        terms: None,
        times: Vec::new(),
    };
    let search = match &tstats.terms {
        Some(search) => search,
        None => &none,
    };
    let known = match &search.terms {
        Some(terms) => sets_known(terms),
        None => true,
    };
    if tstats.has_macro || me.element.is_some() || !known || !is_name(&name) || has_char(&name, '-')
    {
        proof! {
            if let Some(pair) = &me.element {
                assert(me.elements().contains_key(pair.0@));
            }
        }
        return None;
    }
    let Some(asks) = read_all(&tstats.items) else {
        return None;
    };
    let sources = [name];
    let table = Table::events(Plan::source(&sources));
    proof! {
        assert(sources@[0]@ == source_of(*tstats));
        assert(sources@.map_values(|n: String| n@) =~= seq![source_of(*tstats)]);
    }
    let span = value_of(of, "span");
    let fill = value_of(of, "fillnull_value");
    if !is_fitting(me, of, tstats, names, &asks, &table, fill, span) {
        return None;
    }
    proof_decl! { let ghost was = *me; }
    let table = events(me, of, tstats, search, some, table);
    proof_decl! { let ghost (found, mid) = (table, *me); }
    if let Some(text) = span {
        return Some(by_start(me, of, tstats, names, &asks, text, table));
    }
    let table = match fill {
        Some(text) => super::filled::refilled(names, text, table),
        None => table,
    };
    proof_decl! { let ghost read = table; }
    proof! {
        if sets_out(was) && told_tstats(*of, *tstats) {
            lemma_keyed(was, mid, found, read, *of, *tstats);
        }
    }
    let tests = tests(me, &asks, &table);
    let to = grouped(me, names, &asks, &tests, table);
    proof! {
        if sets_out(was) && told_tstats(*of, *tstats) && of.does == Does::Tstats(*tstats) {
            lemma_aside_goes_on(*me, mid);
            lemma_goes_on_same(*me, mid);
            if cut_free(*me, mid) {
                assert(asked_all(asks@) == all_asked(tstats.items@));
                assert(all_tested(*me, read, asked_all(asks@), tests@));
            }
            lemma_last(was, mid, *me, read, to, *of, *tstats);
        }
    }
    Some(to)
}
