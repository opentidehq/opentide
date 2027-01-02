//! `span=` of a `tstats … by _time`: its groups are those of the events by the start of the span that
//! each one's time is in.
//!
//! The plan writes the start in `_time` first and groups that table; the meaning cuts what is grouped
//! by, and its aggregates read the event as it was. Both say the same where no aggregate reads a key
//! or goes by the time ([`told_cut`]), which [`told_spans`](super::tallied::told_spans) asks for.
//!
//! Out of reach ([`span_ready`]) is what [`cut_reached`] and [`starts_stand`] leave out: a time before
//! 1970, a day where the user's zone is not known, and starts that do not stand as their texts do.
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed, one};
use vstd::prelude::*;

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::binned::{
    cut_reached, cut_value, lemma_cut_flow, lemma_same_time, real_of, told_span, value_at,
};
#[cfg(verus_keep_ghost)]
use super::cells::{cell, lemma_column_of, lemma_put, lemma_reads_itself};
#[cfg(verus_keep_ghost)]
use super::counted_flow::all_few;
#[cfg(verus_keep_ghost)]
use super::counted_hours::{all_stand, hours_of, key_at, stands_as_text, times_stand};
#[cfg(verus_keep_ghost)]
use super::counted_lists::lists_settled;
#[cfg(verus_keep_ghost)]
use super::counted_said::{clocked_cols, is_said, keyed_groups};
#[cfg(verus_keep_ghost)]
use super::counted_sums::is_ready;
#[cfg(verus_keep_ghost)]
use super::counted_table::{all_ready, few_texts};
#[cfg(verus_keep_ghost)]
use super::counted_tests::rows_reached;
#[cfg(verus_keep_ghost)]
use super::extracted_said::lemma_field_cell;
#[cfg(verus_keep_ghost)]
use super::flows::{asks_of, cols_of, flows, rows_in};
#[cfg(verus_keep_ghost)]
use super::held::{Whole, is_flat};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{at, field_of, put as put_in_row};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{
    Asked, How, Of, Span, asks_honest, cells_of, event_cut, grouped, groups_layout, held_in,
    known_read, members, names_of, read_of, time_span, tstats_cells, tstats_has,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched, of_events, on_row};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, column_of, field, known_of, place_of, zone_of};
use super::pins::put;
#[cfg(verus_keep_ghost)]
use super::pins::{
    flow_alike, is_read, lemma_places_read, loosely, put_from, row_alike, set_layout, written,
};
use super::table::{Column, Kind, Table};
#[cfg(verus_keep_ghost)]
use super::table::{Running, one_of};
#[cfg(verus_keep_ghost)]
use super::tallied_fill::{
    goes_by_time, lemma_alike_groups, lemma_alike_ready, reads_no_key, same_read, same_reads,
};
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

verus! {

// ---- What is said
/// Whether the keys have the time and the aggregates are proved beside its start: none reads a key,
/// and none goes by the time.
pub(in crate::spl) open spec fn told_cut(by: Seq<Text>, asks: Seq<Asked>) -> bool {
    &&& by.contains("_time"@) && !by.contains("_indextime"@)
    &&& keyed_groups(of_events(), by, asks)
    &&& reads_no_key(by, asks) && !goes_by_time(asks)
}

/// The start of the span that the time of a row is in.
pub(in crate::spl) open spec fn start_at(
    s: Searched,
    span: Span,
    rows: Seq<Record>,
    a: int,
) -> Value {
    match event_cut(s, Some(span), rows[a]) {
        Some(start) => Value::Time(start),
        None => Value::Missing,
    }
}

/// Whether the starts stand as their texts do: whole seconds of as many digits do.
pub(in crate::spl) open spec fn starts_stand(s: Searched, span: Span, rows: Seq<Record>) -> bool {
    forall|a: int, b: int|
        0 <= a < rows.len() && 0 <= b < rows.len() ==> stands_as_text(
            #[trigger] start_at(s, span, rows, a),
            #[trigger] start_at(s, span, rows, b),
        )
}

/// Whether the events that are counted are such that their groups by a span are proved.
pub(in crate::spl) open spec fn span_ready(
    s: Searched,
    by: Seq<Text>,
    span: Span,
    asks: Seq<Asked>,
    rows: Seq<Record>,
) -> bool {
    &&& few_texts(s, of_events(), asks, rows)
    &&& forall|k: Seq<Text>, j: int|
        #![trigger members(rows, tstats_cells(s, by, Some(span), None), k, false), asks[j]]
        0 <= j < asks.len() ==> is_ready(
            asks[j],
            held_in(
                s,
                of_events(),
                members(rows, tstats_cells(s, by, Some(span), None), k, false),
                asks[j].of,
            ),
        )
    &&& forall|i: int| 0 <= i < rows.len() ==> cut_reached(s, of_events(), span, #[trigger] rows[i])
    &&& starts_stand(s, span, rows)
}

/// What is known of the columns where `_time` has the start.
pub(in crate::spl) open spec fn cut_cols() -> Layout {
    set_layout(of_events(), "_time"@, one_of(Kind::Time))
}

/// The tables of the events with the start in `_time`.
pub(in crate::spl) open spec fn cut_events(
    whole: Whole,
    span: Span,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    written(
        loosely(real_of(whole, of_events(), may)),
        "_time"@,
        one_of(Kind::Time),
        value_at(whole, of_events(), span),
    )
}

/// Whether each row of the tables has the time of its event.
pub(in crate::spl) open spec fn have_times(may: spec_fn(Ground, Flow) -> bool) -> bool {
    forall|g: Ground, f: Flow, i: int|
        #![trigger may(g, f), f.rows[i]]
        may(g, f) && 0 <= i < f.rows.len() ==> at(f.rows[i], "$time"@) is Time
}

/// Whether the tables are ready.
pub(in crate::spl) open spec fn spans_reached(
    whole: Whole,
    by: Seq<Text>,
    span: Span,
    asks: Seq<Asked>,
    may: spec_fn(Ground, Flow) -> bool,
) -> bool {
    forall|g: Ground, f: Flow| #[trigger]
        may(g, f) ==> f.cols == of_events() && span_ready(asks_of(g, whole), by, span, asks, f.rows)
}

// ---- The columns
/// What is known of each field.
proof fn lemma_known()
    ensures
        ({
            let (cols, cut) = (of_events(), cut_cols());
            &&& known_of(cols, "_time"@) == one_of(Kind::Time)
            &&& known_of(cut, "_time"@) == one_of(Kind::Time)
            &&& place_of(cols, "_time"@) == "$time"@
            &&& place_of(cut, "_time"@) == column_of("_time"@)
            &&& forall|n: Text| n != "_time"@ ==> #[trigger] known_of(cut, n) == known_of(cols, n)
            &&& forall|n: Text| n != "_time"@ ==> #[trigger] place_of(cut, n) == place_of(cols, n)
            &&& forall|n: Text|
                n != "_time"@ && n != "_indextime"@ ==> !((#[trigger] known_of(
                    cols,
                    n,
                )).kind is Time)
        }),
{
    reveal_strlit("_time");
    reveal_strlit("_indextime");
    assert("_time"@.len() == 5 && "_indextime"@.len() == 10);
}

/// What is said of the groups of the events is said of those of the table with the start.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_cut_cols(by: Seq<Text>, asks: Seq<Asked>, to: Layout)
    requires
        told_cut(by, asks),
        forall|j: int| 0 <= j < asks.len() ==> tstats_has(#[trigger] asks[j]),
    ensures
        keyed_groups(cut_cols(), by, asks),
        clocked_cols(cut_cols(), by, asks, to) ==> clocked_cols(of_events(), by, asks, to),
{
    hide(known_of);
    let (cols, cut) = (of_events(), cut_cols());
    lemma_known();
    lemma_reads(by, asks);
    assert forall|j: int| 0 <= j < asks.len() implies is_said(cut, #[trigger] asks[j])
        && !by.contains(asks[j].name) by {
        assert(is_said(cols, asks[j]));
        assert(known_read(cut, asks[j].of) == known_read(cols, asks[j].of));
        assert(tstats_has(asks[j]));
        assert(!super::tallied_fill::is_timed_by(asks[j].function));
    }
    if clocked_cols(cut, by, asks, to) {
        assert forall|j: int| 0 <= j < asks.len() implies to.known[(#[trigger] asks[j]).name]
            == super::counted_said::ask_column(cols, asks[j]) by {
            assert(known_read(cut, asks[j].of) == known_read(cols, asks[j].of));
            assert(!super::tallied_fill::is_timed_by(asks[j].function));
        }
        assert forall|i: int| 0 <= i < by.len() implies to.known[#[trigger] by[i]]
            == super::counted_said::clock_column(known_of(cols, by[i])) by {
            assert(known_of(cut, by[i]) == known_of(cols, by[i]));
        }
    }
}

/// Each aggregate reads the same of the columns.
proof fn lemma_reads(by: Seq<Text>, asks: Seq<Asked>)
    requires
        told_cut(by, asks),
        forall|j: int| 0 <= j < asks.len() ==> tstats_has(#[trigger] asks[j]),
    ensures
        forall|j: int|
            0 <= j < asks.len() ==> known_read(cut_cols(), (#[trigger] asks[j]).of) == known_read(
                of_events(),
                asks[j].of,
            ),
{
    hide(known_of);
    lemma_known();
    assert forall|j: int| 0 <= j < asks.len() implies known_read(
        cut_cols(),
        (#[trigger] asks[j]).of,
    ) == known_read(of_events(), asks[j].of) by {
        assert(tstats_has(asks[j]));
    }
}

/// What is known of the groups is the same.
#[verifier::spinoff_prover]
proof fn lemma_cut_layout(by: Seq<Text>, asks: Seq<Asked>, after: Flow)
    requires
        told_cut(by, asks),
        forall|j: int| 0 <= j < asks.len() ==> tstats_has(#[trigger] asks[j]),
        groups_layout(cut_cols(), by, names_of(asks), after),
        asks_honest(cut_cols(), asks, after),
    ensures
        groups_layout(of_events(), by, names_of(asks), after),
        asks_honest(of_events(), asks, after),
{
    hide(super::meaning::stages::statistics::honest);
    lemma_known();
    lemma_reads(by, asks);
    assert forall|i: int| 0 <= i < by.len() implies known_of(cut_cols(), #[trigger] by[i])
        == known_of(of_events(), by[i]) by {}
}

// ---- The rows
/// The start that a row gets is the one of the meaning.
proof fn lemma_start(s: Searched, span: Span, e: Record)
    requires
        super::cells::is_plain_row(e),
        told_span(Some(span)),
        at(e, "$time"@) is Time,
    ensures
        ({
            let v = cut_value(
                zone_of(on_row(s, of_events(), e)),
                span,
                field_of(s, of_events(), e, "_time"@),
            );
            v is Time && event_cut(s, Some(span), e) == Some(v->Time_0)
        }),
{
    lemma_known();
    lemma_field_cell(s, of_events(), e, "_time"@);
    lemma_reads_itself(e, "$time"@);
    let t = at(e, "$time"@);
    assert(listed(t) =~= seq![t]);
    assert(field_of(s, of_events(), e, "_time"@) == t);
}

/// A row with the start is one that an aggregate reads the same of, and its keys are those of the
/// meaning.
#[verifier::spinoff_prover]
proof fn lemma_one_cut(
    g: Ground,
    whole: Whole,
    by: Seq<Text>,
    span: Span,
    asks: Seq<Asked>,
    e: Record,
    near: Record,
    r: Record,
)
    requires
        told_cut(by, asks),
        told_span(Some(span)),
        forall|j: int| 0 <= j < asks.len() ==> tstats_has(#[trigger] asks[j]),
        at(e, "$time"@) is Time,
        row_alike(near, e),
        row_alike(
            r,
            put_in_row(near, column_of("_time"@), value_at(whole, of_events(), span)(g, near)),
        ),
    ensures
        same_read(asks_of(g, whole), cut_cols(), of_events(), asks, r, e),
        cells_of(asks_of(g, whole), cut_cols(), by)(r) == tstats_cells(
            asks_of(g, whole),
            by,
            Some(span),
            None,
        )(e),
{
    hide(event_cut);
    hide(known_of);
    hide(place_of);
    hide(field);
    let (s, cols, cut) = (asks_of(g, whole), of_events(), cut_cols());
    let c = column_of("_time"@);
    let v = value_at(whole, cols, span)(g, near);
    lemma_known();
    lemma_places_read(cols);
    lemma_same_time(s, cols, near, e);
    lemma_start(s, span, e);
    assert(v is Time);
    assert(listed(v) =~= seq![v]);
    lemma_put(near, c, v);
    assert forall|n: Text| n != "_time"@ implies #[trigger] field_of(s, cut, r, n) == field_of(
        s,
        cols,
        e,
        n,
    ) by {
        let p = place_of(cols, n);
        assert(place_of(cut, n) == p);
        lemma_field_cell(s, cut, r, n);
        lemma_field_cell(s, cols, e, n);
        assert(p != c) by {
            reveal(place_of);
            lemma_column_of(n, "_time"@);
            super::cells::lemma_time_names();
            lemma_column_of("_time"@, "_indextime"@);
        }
        assert(is_read(p));
        assert(cell(r, p) == cell(near, p));
        assert(cell(near, p) == cell(e, p));
    }
    assert(field_of(s, cut, r, "_time"@) == v) by {
        lemma_field_cell(s, cut, r, "_time"@);
        assert(is_read(c));
        assert(cell(r, c) == v);
    }
    assert(cells_of(s, cut, by)(r) =~= tstats_cells(s, by, Some(span), None)(e)) by {
        assert forall|i: int| 0 <= i < by.len() implies #[trigger] cells_of(s, cut, by)(r)[i]
            == tstats_cells(s, by, Some(span), None)(e)[i] by {
            if by[i] != "_time"@ {
                assert(field_of(s, cut, r, by[i]) == field_of(s, cols, e, by[i]));
            }
        }
    }
    assert forall|j: int| 0 <= j < asks.len() implies read_of(s, cut, r, (#[trigger] asks[j]).of)
        == read_of(s, cols, e, asks[j].of) by {
        assert(tstats_has(asks[j]));
        if let Of::Field(n) = asks[j].of {
            assert(n != "_time"@);
            assert(field_of(s, cut, r, n) == field_of(s, cols, e, n));
        }
    }
}

/// Whether the rows of a table are those of another with their start.
spec fn is_cut_of(
    s: Searched,
    by: Seq<Text>,
    span: Span,
    asks: Seq<Asked>,
    was: Seq<Record>,
    rows: Seq<Record>,
) -> bool {
    &&& same_reads(s, cut_cols(), of_events(), asks, rows, was)
    &&& forall|i: int|
        0 <= i < rows.len() ==> cells_of(s, cut_cols(), by)(#[trigger] rows[i]) == tstats_cells(
            s,
            by,
            Some(span),
            None,
        )(was[i])
}

/// The table that a table with the start is of.
#[verifier::spinoff_prover]
proof fn lemma_cut_rows(
    g: Ground,
    whole: Whole,
    by: Seq<Text>,
    span: Span,
    asks: Seq<Asked>,
    may: spec_fn(Ground, Flow) -> bool,
    f: Flow,
) -> (was: Flow)
    requires
        told_cut(by, asks),
        told_span(Some(span)),
        forall|j: int| 0 <= j < asks.len() ==> tstats_has(#[trigger] asks[j]),
        have_times(may),
        cut_events(whole, span, may)(g, f),
    ensures
        may(g, was),
        was.cols == of_events(),
        is_cut_of(asks_of(g, whole), by, span, asks, was.rows, f.rows),
{
    hide(told_cut);
    hide(told_span);
    hide(tstats_has);
    hide(same_read);
    hide(row_alike);
    hide(cut_cols);
    hide(tstats_cells);
    hide(cells_of);
    hide(value_at);
    let sound = real_of(whole, of_events(), may);
    let value = value_at(whole, of_events(), span);
    let near = choose|near: Flow| #[trigger]
        loosely(sound)(g, near) && f.cols == set_layout(near.cols, "_time"@, one_of(Kind::Time))
            && f.rows.len() == near.rows.len() && forall|i: int|
            0 <= i < f.rows.len() ==> row_alike(
                #[trigger] f.rows[i],
                put_in_row(near.rows[i], column_of("_time"@), value(g, near.rows[i])),
            );
    let was = choose|was: Flow| #[trigger] sound(g, was) && flow_alike(near, was);
    assert(may(g, was));
    assert forall|i: int| 0 <= i < f.rows.len() implies same_read(
        asks_of(g, whole),
        cut_cols(),
        of_events(),
        asks,
        #[trigger] f.rows[i],
        was.rows[i],
    ) && cells_of(asks_of(g, whole), cut_cols(), by)(f.rows[i]) == tstats_cells(
        asks_of(g, whole),
        by,
        Some(span),
        None,
    )(was.rows[i]) by {
        assert(row_alike(near.rows[i], was.rows[i]));
        assert(at(was.rows[i], "$time"@) is Time);
        lemma_one_cut(g, whole, by, span, asks, was.rows[i], near.rows[i], f.rows[i]);
    }
    was
}

// ---- What is ready
/// The times of a table with the start stand where the starts do.
#[verifier::spinoff_prover]
proof fn lemma_cut_stands(
    s: Searched,
    by: Seq<Text>,
    span: Span,
    asks: Seq<Asked>,
    was: Seq<Record>,
    rows: Seq<Record>,
)
    requires
        told_cut(by, asks),
        is_cut_of(s, by, span, asks, was, rows),
        starts_stand(s, span, was),
    ensures
        times_stand(s, cut_cols(), by, rows),
{
    hide(stands_as_text);
    hide(event_cut);
    hide(same_read);
    hide(known_of);
    hide(field);
    lemma_known();
    let cut = cut_cols();
    assert forall|a: int, i: int|
        0 <= a < rows.len() && 0 <= i < by.len() && known_of(
            cut,
            by[i],
        ).kind is Time implies #[trigger] key_at(s, cut, by, rows, a, i) == start_at(
        s,
        span,
        was,
        a,
    ) by {
        assert(by.contains(by[i]));
        assert(by[i] == "_time"@);
        assert(cells_of(s, cut, by)(rows[a]) == tstats_cells(s, by, Some(span), None)(was[a]));
        assert(cells_of(s, cut, by)(rows[a])[i] == key_at(s, cut, by, rows, a, i));
        assert(tstats_cells(s, by, Some(span), None)(was[a])[i] == start_at(s, span, was, a));
    }
}

/// The tables with the start are ready to be grouped where the events are.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_cut_ready(
    whole: Whole,
    by: Seq<Text>,
    span: Span,
    asks: Seq<Asked>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        told_cut(by, asks),
        told_span(Some(span)),
        forall|j: int| 0 <= j < asks.len() ==> tstats_has(#[trigger] asks[j]),
        have_times(may),
        spans_reached(whole, by, span, asks, may),
    ensures
        all_few(whole, cut_cols(), by, asks, cut_events(whole, span, may)),
        all_stand(whole, cut_cols(), by, cut_events(whole, span, may)),
{
    hide(told_cut);
    hide(told_span);
    hide(few_texts);
    hide(all_ready);
    hide(rows_reached);
    hide(times_stand);
    hide(starts_stand);
    hide(cut_reached);
    hide(cut_cols);
    hide(same_reads);
    hide(cut_events);
    hide(have_times);
    hide(cells_of);
    hide(tstats_cells);
    hide(is_ready);
    hide(held_in);
    let (cut, more) = (cut_cols(), cut_events(whole, span, may));
    assert forall|j: int| 0 <= j < asks.len() implies !((#[trigger] asks[j]).function is List) && !(
    asks[j].of is Says) by {
        assert(tstats_has(asks[j]));
    }
    assert(lists_settled(whole, cut, asks, more));
    assert forall|g: Ground, f: Flow| #[trigger] more(g, f) implies few_texts(
        asks_of(g, whole),
        cut,
        asks,
        f.rows,
    ) && all_ready(asks_of(g, whole), cut, by, asks, f.rows) && rows_reached(
        asks_of(g, whole),
        cut,
        asks,
        f.rows,
    ) && times_stand(asks_of(g, whole), cut, by, f.rows) by {
        let s = asks_of(g, whole);
        let was = lemma_cut_rows(g, whole, by, span, asks, may, f);
        let y = tstats_cells(s, by, Some(span), None);
        assert(span_ready(s, by, span, asks, was.rows));
        lemma_alike_ready(s, cut, of_events(), by, asks, y, was.rows, f.rows);
        lemma_cut_stands(s, by, span, asks, was.rows, f.rows);
    }
}

// ---- The groups
/// The groups of a table with the start are those that the command says of the events.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_cut_groups(
    g: Ground,
    whole: Whole,
    by: Seq<Text>,
    span: Span,
    asks: Seq<Asked>,
    may: spec_fn(Ground, Flow) -> bool,
    after: Flow,
) -> (was: Flow)
    requires
        told_cut(by, asks),
        told_span(Some(span)),
        forall|j: int| 0 <= j < asks.len() ==> tstats_has(#[trigger] asks[j]),
        have_times(may),
        hours_of(whole, cut_cols(), by, asks, cut_events(whole, span, may))(g, after),
    ensures
        may(g, was),
        grouped(
            asks_of(g, whole),
            of_events(),
            was.rows,
            tstats_cells(asks_of(g, whole), by, Some(span), None),
            by,
            asks,
            How { all: false, once: false, chart: false },
            after,
        ),
{
    hide(told_cut);
    hide(told_span);
    hide(tstats_has);
    hide(grouped);
    hide(cut_cols);
    hide(same_reads);
    hide(cut_events);
    hide(have_times);
    hide(groups_layout);
    hide(asks_honest);
    let (s, cut, more) = (asks_of(g, whole), cut_cols(), cut_events(whole, span, may));
    let how = How { all: false, once: false, chart: false };
    let had = choose|had: Flow| #[trigger]
        more(g, had) && had.cols == cut && grouped(
            s,
            cut,
            had.rows,
            cells_of(s, cut, by),
            by,
            asks,
            how,
            after,
        );
    let was = lemma_cut_rows(g, whole, by, span, asks, may, had);
    assert(groups_layout(cut, by, names_of(asks), after) && asks_honest(cut, asks, after)) by {
        reveal(grouped);
    }
    lemma_cut_layout(by, asks, after);
    lemma_alike_groups(
        s,
        cut,
        of_events(),
        by,
        asks,
        cells_of(s, cut, by),
        tstats_cells(s, by, Some(span), None),
        was.rows,
        had.rows,
        after,
    );
    was
}

} // verus!

/// Whether the start of a span is proved.
#[verus_spec(r => ensures r == told_span(time_span(span@)))]
pub(super) fn is_proved(me: &Lowering<'_>, span: &str) -> bool {
    me.cut(Term::field("$time", None), span).is_some()
}

/// The table with the start of the span in `_time`.
#[verus_spec(r =>
    requires
        told_span(time_span(span@)),
    ensures
        table.order is By ==> r.order is By,
        cols_of(table) == of_events() ==> cols_of(r) == cut_cols()
            && forall|may: spec_fn(Ground, Flow) -> bool| #![trigger flows(*me, table, may)]
                flows(*me, table, may) && (forall|g: Ground, f: Flow, i: int|
                    #![trigger may(g, f), f.rows[i]]
                    may(g, f) && 0 <= i < f.rows.len() ==> cut_reached(asks_of(g, me.whole()), of_events(), time_span(span@)->0, f.rows[i]))
                ==> flows(*me, r, cut_events(me.whole(), time_span(span@)->0, may)),
)]
pub(super) fn with_start(me: &Lowering<'_>, span: &str, table: Table) -> Table {
    let read = me.field("_time", &table);
    proof_decl! { let ghost time = read.term; }
    let Some(term) = me.cut(read.term, span) else {
        proof! { assert(false); }
        return table;
    };
    let column = Column::one(Kind::Time);
    let to = put(table, "_time", term, column);
    proof! {
        let cut = time_span(span@)->0;
        lemma_known();
        assert forall|may: spec_fn(Ground, Flow) -> bool| cols_of(table) == of_events() && #[trigger] flows(*me, table, may) && (forall|g: Ground, f: Flow, i: int|
            #![trigger may(g, f), f.rows[i]]
            may(g, f) && 0 <= i < f.rows.len() ==> cut_reached(asks_of(g, me.whole()), of_events(), cut, f.rows[i]))
            implies flows(*me, to, cut_events(me.whole(), cut, may)) by {
            lemma_cut_flow(*me, table, to, "_time"@, cut, time, term, may);
        }
    }
    to
}
