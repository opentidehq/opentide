//! `fillnull_value=` of a `tstats`: its groups are those of the events as they were, where a key
//! that an event lacks is the text.
//!
//! The plan fills the keys first and groups that table; the meaning fills what is grouped by, and
//! its aggregates read the event as it was. Both say the same where no aggregate reads a key
//! ([`reads_no_key`]), which [`told_tstats`](super::tallied::told_tstats) asks for.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::value::{Record, Text, Value, one};
use vstd::prelude::*;

use super::cells::{cell, lemma_column_of, lemma_one_twice};
use super::counted_ends::by_time;
use super::counted_flow::all_few;
use super::counted_lists::{is_listed, lists_settled};
use super::counted_said::{grouped_cols, is_said, told_groups};
use super::counted_sums::is_ready;
use super::counted_table::{all_ready, few_texts, key_ready};
use super::counted_tests::rows_reached;
use super::extracted_said::lemma_field_cell;
use super::filled::{
    are_filled_in, columns_of, is_filled, lemma_still_filled, next_layout, refill_row, refills,
};
use super::flows::asks_of;
use super::held::Whole;
use super::meaning::stages::rows::{field_of, texts_written, with_text};
use super::meaning::stages::statistics::{
    Asked, Function, How, Of, all_groups, asks_honest, cells_of, gives, grouped, groups_layout,
    has_all, held_in, known_read, members, names_of, read_of, tstats_cells, tstats_has,
};
use super::meaning::stages::{Flow, Searched, of_events};
use super::meaning::{Layout, column_of, known_of, place_of};
use super::pins::{is_read, lemma_places_read};
use crate::told::plans::Ground;

verus! {

// ---- What is said
/// Whether no aggregate reads a key.
pub(in crate::spl) open spec fn reads_no_key(by: Seq<Text>, asks: Seq<Asked>) -> bool {
    forall|j: int|
        0 <= j < asks.len() ==> ((#[trigger] asks[j]).of matches Of::Field(name) ==> !by.contains(
            name,
        ))
}

/// Whether what each aggregate reads of each group is such that it is proved of it, where the
/// keys are filled.
pub(in crate::spl) open spec fn fill_ready(
    s: Searched,
    by: Seq<Text>,
    asks: Seq<Asked>,
    rows: Seq<Record>,
    v: Text,
) -> bool {
    forall|k: Seq<Text>, j: int|
        #![trigger members(rows, tstats_cells(s, by, None, Some(v)), k, false), asks[j]]
        0 <= j < asks.len() ==> is_ready(
            asks[j],
            held_in(
                s,
                of_events(),
                members(rows, tstats_cells(s, by, None, Some(v)), k, false),
                asks[j].of,
            ),
        )
}

// ---- The columns
/// What is known of the columns where some are filled.
proof fn lemma_columns(cols: Layout, by: Seq<Text>)
    requires
        by.no_duplicates(),
        are_filled_in(cols, by),
    ensures
        ({
            let to = texts_written(cols, by, false);
            &&& to.clock == cols.clock && to.arrival == cols.arrival && to.elements == cols.elements
            &&& to.closed == cols.closed
            &&& forall|n: Text| #[trigger]
                known_of(to, n) == if by.contains(n) {
                    with_text(known_of(cols, n), false)
                } else {
                    known_of(cols, n)
                }
            &&& forall|n: Text| #[trigger] place_of(to, n) == place_of(cols, n)
        }),
    decreases by.len(),
{
    if by.len() > 0 {
        let (name, rest) = (by[0], by.skip(1));
        let next = next_layout(cols, name);
        assert(is_filled(cols, by[0]));
        assert forall|i: int| 0 <= i < rest.len() implies is_filled(next, #[trigger] rest[i]) by {
            assert(rest[i] == by[i + 1]);
            lemma_still_filled(cols, name, by[i + 1]);
        }
        lemma_columns(next, rest);
        let to = texts_written(cols, by, false);
        assert(to == texts_written(next, rest, false));
        assert forall|n: Text| #[trigger] place_of(to, n) == place_of(cols, n) by {
            assert(place_of(to, n) == place_of(next, n));
        }
        assert forall|n: Text| #[trigger]
            known_of(to, n) == (if by.contains(n) {
                with_text(known_of(cols, n), false)
            } else {
                known_of(cols, n)
            }) by {
            assert(known_of(to, n) == if rest.contains(n) {
                with_text(known_of(next, n), false)
            } else {
                known_of(next, n)
            });
            if rest.contains(n) {
                let i = choose|i: int| 0 <= i < rest.len() && rest[i] == n;
                assert(by[i + 1] == n);
                assert(n != name);
            } else if by.contains(n) {
                let i = choose|i: int| 0 <= i < by.len() && by[i] == n;
                if i > 0 {
                    assert(rest[i - 1] == n);
                }
                assert(n == name);
            }
            if n == name {
                assert(by.contains(by[0]));
            }
        }
    }
}

/// The keys of a `tstats` are fields that are filled.
pub(in crate::spl) proof fn lemma_keys_filled(by: Seq<Text>, asks: Seq<Asked>)
    requires
        told_groups(of_events(), by, asks),
    ensures
        are_filled_in(of_events(), by),
{
    let cols = of_events();
    assert forall|i: int| 0 <= i < by.len() implies is_filled(cols, #[trigger] by[i]) by {
        assert(!(known_of(cols, by[i]).kind is Time));
    }
}

/// Each aggregate reads the same of the columns.
proof fn lemma_known_read(by: Seq<Text>, asks: Seq<Asked>, j: int)
    requires
        told_groups(of_events(), by, asks),
        reads_no_key(by, asks),
        0 <= j < asks.len(),
        tstats_has(asks[j]),
    ensures
        known_read(texts_written(of_events(), by, false), asks[j].of) == known_read(
            of_events(),
            asks[j].of,
        ),
{
    lemma_keys_filled(by, asks);
    lemma_columns(of_events(), by);
}

/// What is said of the groups of the events is said of those of the table that is filled.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_filled_groups(by: Seq<Text>, asks: Seq<Asked>, to: Layout)
    requires
        told_groups(of_events(), by, asks),
        reads_no_key(by, asks),
        forall|j: int| 0 <= j < asks.len() ==> tstats_has(#[trigger] asks[j]),
    ensures
        told_groups(texts_written(of_events(), by, false), by, asks),
        grouped_cols(texts_written(of_events(), by, false), by, asks, to) ==> grouped_cols(
            of_events(),
            by,
            asks,
            to,
        ),
{
    let (cols, full) = (of_events(), texts_written(of_events(), by, false));
    lemma_keys_filled(by, asks);
    lemma_columns(cols, by);
    assert(!by.contains("_time"@)) by {
        if by.contains("_time"@) {
            let i = choose|i: int| 0 <= i < by.len() && by[i] == "_time"@;
            assert(!(known_of(cols, by[i]).kind is Time));
        }
    }
    assert(known_of(full, "_time"@) == known_of(cols, "_time"@));
    assert forall|j: int| 0 <= j < asks.len() implies is_said(full, #[trigger] asks[j])
        && !by.contains(asks[j].name) by {
        lemma_known_read(by, asks, j);
        assert(is_said(cols, asks[j]));
    }
    assert forall|i: int| 0 <= i < by.len() implies !(known_of(full, #[trigger] by[i]).kind is Time)
        && super::counted_said::key_column(known_of(full, by[i]))
        == super::counted_said::key_column(known_of(cols, by[i])) by {
        assert(by.contains(by[i]));
    }
    if grouped_cols(full, by, asks, to) {
        assert forall|j: int| 0 <= j < asks.len() implies to.known[(#[trigger] asks[j]).name]
            == super::counted_said::ask_column(cols, asks[j]) by {
            lemma_known_read(by, asks, j);
        }
        assert forall|i: int| 0 <= i < by.len() implies to.known[#[trigger] by[i]]
            == super::counted_said::key_column(known_of(cols, by[i])) by {}
    }
}

// ---- The rows
/// Whether a function goes by the time of the rows.
pub(in crate::spl) open spec fn is_timed_by(f: Function) -> bool {
    by_time(f) || f is EarliestTime || f is LatestTime
}

/// Whether one of some aggregates does.
pub(in crate::spl) open spec fn goes_by_time(asks: Seq<Asked>) -> bool {
    exists|j: int| 0 <= j < asks.len() && is_timed_by((#[trigger] asks[j]).function)
}

/// Whether two rows, each of its columns, are the same to some aggregates, and have the same time
/// where one of them goes by it.
pub(in crate::spl) open spec fn same_read(
    s: Searched,
    full: Layout,
    cols: Layout,
    asks: Seq<Asked>,
    a: Record,
    b: Record,
) -> bool {
    &&& goes_by_time(asks) ==> field_of(s, full, a, "_time"@) == field_of(s, cols, b, "_time"@)
    &&& forall|j: int|
        0 <= j < asks.len() ==> read_of(s, full, a, (#[trigger] asks[j]).of) == read_of(
            s,
            cols,
            b,
            asks[j].of,
        )
}

/// The same of some rows, one by one.
pub(in crate::spl) open spec fn same_reads(
    s: Searched,
    full: Layout,
    cols: Layout,
    asks: Seq<Asked>,
    a: Seq<Record>,
    b: Seq<Record>,
) -> bool {
    a.len() == b.len() && forall|i: int|
        0 <= i < a.len() ==> #[trigger] same_read(s, full, cols, asks, a[i], b[i])
}

/// A row that is filled is one that an aggregate reads the same of, and its keys are those of the
/// meaning.
#[verifier::spinoff_prover]
proof fn lemma_one_row(
    s: Searched,
    by: Seq<Text>,
    asks: Seq<Asked>,
    v: Text,
    was: Record,
    r: Record,
)
    requires
        told_groups(of_events(), by, asks),
        reads_no_key(by, asks),
        forall|j: int| 0 <= j < asks.len() ==> tstats_has(#[trigger] asks[j]),
        refill_row(by, v, was, r),
    ensures
        same_read(s, texts_written(of_events(), by, false), of_events(), asks, r, was),
        cells_of(s, texts_written(of_events(), by, false), by)(r) == tstats_cells(
            s,
            by,
            None,
            Some(v),
        )(was),
{
    let (cols, full) = (of_events(), texts_written(of_events(), by, false));
    lemma_keys_filled(by, asks);
    lemma_columns(cols, by);
    lemma_places_read(cols);
    assert forall|n: Text| !by.contains(n) implies #[trigger] field_of(s, full, r, n) == field_of(
        s,
        cols,
        was,
        n,
    ) by {
        let p = place_of(cols, n);
        assert(place_of(full, n) == p);
        lemma_field_cell(s, full, r, n);
        lemma_field_cell(s, cols, was, n);
        assert(!columns_of(by).contains(p)) by {
            if columns_of(by).contains(p) {
                let i = choose|i: int| 0 <= i < by.len() && columns_of(by)[i] == p;
                lemma_column_of(by[i], n);
                assert(by.contains(by[i]));
            }
        }
        assert(is_read(p));
        assert(cell(r, p) == cell(was, p));
    }
    assert forall|i: int| 0 <= i < by.len() implies by[i] != "_time"@ && #[trigger] field_of(
        s,
        full,
        r,
        by[i],
    ) == (match field_of(s, cols, was, by[i]) {
        Value::Missing => Value::Str(v),
        x => x,
    }) by {
        let (n, c) = (by[i], column_of(by[i]));
        assert(is_filled(cols, by[i]));
        assert(place_of(cols, n) == c && place_of(full, n) == c);
        lemma_field_cell(s, full, r, n);
        lemma_field_cell(s, cols, was, n);
        assert(columns_of(by)[i] == c);
        assert(is_read(c));
        lemma_one_twice(cell(was, c));
    }
    assert(!by.contains("_time"@));
    assert(cells_of(s, full, by)(r) =~= tstats_cells(s, by, None, Some(v))(was));
    assert forall|j: int| 0 <= j < asks.len() implies read_of(s, full, r, (#[trigger] asks[j]).of)
        == read_of(s, cols, was, asks[j].of) by {
        assert(tstats_has(asks[j]));
    }
}

/// The values that are read are the same.
proof fn lemma_same_held(
    s: Searched,
    full: Layout,
    cols: Layout,
    asks: Seq<Asked>,
    a: Seq<Record>,
    b: Seq<Record>,
    j: int,
)
    requires
        same_reads(s, full, cols, asks, a, b),
        0 <= j < asks.len(),
    ensures
        held_in(s, full, a, asks[j].of) == held_in(s, cols, b, asks[j].of),
    decreases a.len(),
{
    if a.len() > 0 {
        let (x, y) = (a.drop_last(), b.drop_last());
        assert forall|i: int| 0 <= i < x.len() implies #[trigger] same_read(
            s,
            full,
            cols,
            asks,
            x[i],
            y[i],
        ) by {
            assert(same_read(s, full, cols, asks, a[i], b[i]));
        }
        lemma_same_held(s, full, cols, asks, x, y, j);
        assert(same_read(s, full, cols, asks, a[a.len() - 1], b[a.len() - 1]));
    }
}

/// So is what an aggregate may give.
#[verifier::spinoff_prover]
proof fn lemma_same_gives(
    s: Searched,
    full: Layout,
    cols: Layout,
    asks: Seq<Asked>,
    a: Seq<Record>,
    b: Seq<Record>,
    j: int,
    v: Value,
)
    requires
        same_reads(s, full, cols, asks, a, b),
        0 <= j < asks.len(),
        gives(s, full, a, false, asks[j], v),
    ensures
        gives(s, cols, b, false, asks[j], v),
{
    use super::meaning::stages::statistics::{at_end, at_time, numbers_in, outer, texts_in};
    hide(at_end);
    hide(at_time);
    hide(numbers_in);
    hide(outer);
    hide(texts_in);
    hide(held_in);
    hide(field_of);
    hide(read_of);
    lemma_same_held(s, full, cols, asks, a, b, j);
    let of = asks[j].of;
    let timed = is_timed_by(asks[j].function);
    assert(timed ==> goes_by_time(asks));
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] read_of(s, full, a[i], of) == read_of(
        s,
        cols,
        b[i],
        of,
    ) && (timed ==> field_of(s, full, a[i], "_time"@) == field_of(s, cols, b[i], "_time"@)) by {
        assert(same_read(s, full, cols, asks, a[i], b[i]));
    }
    lemma_same_ends(s, full, cols, a, b, of, timed);
}

/// The rows that the first, the last and the ones by time are taken from stand at the same places.
#[verifier::spinoff_prover]
proof fn lemma_same_ends(
    s: Searched,
    full: Layout,
    cols: Layout,
    a: Seq<Record>,
    b: Seq<Record>,
    of: Of,
    timed: bool,
)
    requires
        a.len() == b.len(),
        forall|i: int|
            0 <= i < a.len() ==> #[trigger] read_of(s, full, a[i], of) == read_of(s, cols, b[i], of)
                && (timed ==> field_of(s, full, a[i], "_time"@) == field_of(
                s,
                cols,
                b[i],
                "_time"@,
            )),
    ensures
        forall|last: bool, v: Value| #[trigger]
            super::meaning::stages::statistics::at_end(s, full, a, of, last, v)
                ==> super::meaning::stages::statistics::at_end(s, cols, b, of, last, v),
        timed ==> forall|last: bool, time: bool, v: Value| #[trigger]
            super::meaning::stages::statistics::at_time(s, full, a, of, last, time, v)
                ==> super::meaning::stages::statistics::at_time(s, cols, b, of, last, time, v),
{
    use super::meaning::stages::statistics::{
        at_end,
        at_time,
        end_row,
        has_value,
        some_has,
        timed_row,
        untimed,
    };
    hide(field_of);
    hide(read_of);
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] has_value(s, full, a[i], of)
        == has_value(s, cols, b[i], of) by {
        assert(read_of(s, full, a[i], of) == read_of(s, cols, b[i], of));
    }
    assert(some_has(s, full, a, of) == some_has(s, cols, b, of)) by {
        if some_has(s, full, a, of) {
            let i = choose|i: int| 0 <= i < a.len() && has_value(s, full, #[trigger] a[i], of);
            assert(has_value(s, cols, b[i], of));
        }
        if some_has(s, cols, b, of) {
            let i = choose|i: int| 0 <= i < b.len() && has_value(s, cols, #[trigger] b[i], of);
            assert(has_value(s, full, a[i], of));
        }
    }
    assert forall|i: int| 0 <= i < a.len() implies {
        &&& read_of(s, full, #[trigger] a[i], of) == read_of(s, cols, b[i], of)
        &&& timed ==> field_of(s, full, a[i], "_time"@) == field_of(s, cols, b[i], "_time"@)
    } by {
        assert(read_of(s, full, a[i], of) == read_of(s, cols, b[i], of));
    }
    assert forall|last: bool, i: int|
        0 <= i < a.len() && #[trigger] end_row(s, full, a, of, last, i) implies end_row(
        s,
        cols,
        b,
        of,
        last,
        i,
    ) by {
        assert forall|j: int|
            0 <= j < b.len() && has_value(s, cols, #[trigger] b[j], of) implies if last {
            j <= i
        } else {
            i <= j
        } by {
            assert(has_value(s, full, a[j], of));
        }
        assert(has_value(s, full, a[i], of));
    }
    assert forall|last: bool, i: int|
        timed && 0 <= i < a.len() && #[trigger] timed_row(
            s,
            full,
            a,
            of,
            last,
            i,
        ) implies timed_row(s, cols, b, of, last, i) by {
        assert(has_value(s, full, a[i], of));
        assert forall|j: int|
            0 <= j < b.len() && has_value(s, cols, #[trigger] b[j], of) implies if last {
            super::meaning::stages::statistics::row_time(s, cols, b[j])->0
                <= super::meaning::stages::statistics::row_time(s, cols, b[i])->0
        } else {
            super::meaning::stages::statistics::row_time(s, cols, b[i])->0
                <= super::meaning::stages::statistics::row_time(s, cols, b[j])->0
        } by {
            assert(has_value(s, full, a[j], of));
        }
    }
    if timed && untimed(s, full, a, of) {
        let j = choose|j: int|
            0 <= j < a.len() && has_value(s, full, #[trigger] a[j], of)
                && super::meaning::stages::statistics::row_time(s, full, a[j]) is None;
        assert(has_value(s, cols, b[j], of));
        assert(untimed(s, cols, b, of));
    }
    assert forall|last: bool, v: Value| #[trigger] at_end(s, full, a, of, last, v) implies at_end(
        s,
        cols,
        b,
        of,
        last,
        v,
    ) by {
        if some_has(s, full, a, of) {
            let i = choose|i: int|
                0 <= i < a.len() && #[trigger] end_row(s, full, a, of, last, i)
                    && super::meaning::stages::statistics::like(
                    v,
                    super::meaning::stages::statistics::values_of(
                        read_of(s, full, a[i], of),
                    ).last(),
                );
            assert(end_row(s, cols, b, of, last, i));
        }
    }
    assert forall|last: bool, time: bool, v: Value|
        timed && #[trigger] at_time(s, full, a, of, last, time, v) implies at_time(
        s,
        cols,
        b,
        of,
        last,
        time,
        v,
    ) by {
        if some_has(s, full, a, of) && !untimed(s, full, a, of) {
            let i = choose|i: int|
                0 <= i < a.len() && #[trigger] timed_row(s, full, a, of, last, i)
                    && super::meaning::stages::statistics::like(
                    v,
                    if time {
                        field_of(s, full, a[i], "_time"@)
                    } else {
                        super::meaning::stages::statistics::values_of(read_of(s, full, a[i], of))[0]
                    },
                );
            assert(timed_row(s, cols, b, of, last, i));
        }
    }
}

/// The rows of a group stay the same, one by one.
#[verifier::spinoff_prover]
proof fn lemma_same_members(
    s: Searched,
    full: Layout,
    cols: Layout,
    asks: Seq<Asked>,
    a: Seq<Record>,
    b: Seq<Record>,
    x: spec_fn(Record) -> Seq<Value>,
    y: spec_fn(Record) -> Seq<Value>,
    k: Seq<Text>,
)
    requires
        same_reads(s, full, cols, asks, a, b),
        forall|i: int| 0 <= i < a.len() ==> x(#[trigger] a[i]) == y(b[i]),
    ensures
        same_reads(s, full, cols, asks, members(a, x, k, false), members(b, y, k, false)),
    decreases a.len(),
{
    hide(same_read);
    hide(super::meaning::stages::statistics::times_in);
    if a.len() > 0 {
        let (p, q, n) = (a.drop_last(), b.drop_last(), a.len() - 1);
        assert forall|i: int| 0 <= i < p.len() implies #[trigger] same_read(
            s,
            full,
            cols,
            asks,
            p[i],
            q[i],
        ) && x(p[i]) == y(q[i]) by {
            assert(same_read(s, full, cols, asks, a[i], b[i]));
            assert(x(a[i]) == y(b[i]));
        }
        assert forall|i: int| 0 <= i < p.len() implies x(#[trigger] p[i]) == y(q[i]) by {
            assert(same_read(s, full, cols, asks, p[i], q[i]));
        }
        lemma_same_members(s, full, cols, asks, p, q, x, y, k);
        assert(same_read(s, full, cols, asks, a[n], b[n]));
        assert(x(a[n]) == y(b[n]));
        let (c, d) = (members(a, x, k, false), members(b, y, k, false));
        let less = members(p, x, k, false);
        assert forall|i: int| 0 <= i < c.len() implies #[trigger] same_read(
            s,
            full,
            cols,
            asks,
            c[i],
            d[i],
        ) by {
            if i < less.len() {
                assert(same_read(s, full, cols, asks, less[i], members(q, y, k, false)[i]));
            }
        }
    }
}

// ---- The groups
/// Two tables that are the same to the aggregates and have the same keys have the same groups.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_alike_groups(
    s: Searched,
    full: Layout,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    x: spec_fn(Record) -> Seq<Value>,
    y: spec_fn(Record) -> Seq<Value>,
    was: Seq<Record>,
    rows: Seq<Record>,
    after: Flow,
)
    requires
        same_reads(s, full, cols, asks, rows, was),
        forall|i: int| 0 <= i < rows.len() ==> x(#[trigger] rows[i]) == y(was[i]),
        groups_layout(cols, by, names_of(asks), after),
        asks_honest(cols, asks, after),
        grouped(s, full, rows, x, by, asks, How { all: false, once: false, chart: false }, after),
    ensures
        grouped(s, cols, was, y, by, asks, How { all: false, once: false, chart: false }, after),
{
    hide(gives);
    hide(members);
    hide(same_read);
    hide(groups_layout);
    hide(asks_honest);
    hide(super::meaning::stages::statistics::has_keys);
    hide(super::meaning::stages::statistics::only_has);
    hide(super::meaning::stages::statistics::honest);
    hide(super::meaning::stages::statistics::groups_order);
    assert forall|a: Seq<Record>, b: Seq<Record>, row: Record|
        same_reads(s, full, cols, asks, a, b) && #[trigger] has_all(
            s,
            full,
            a,
            false,
            asks,
            after.cols,
            row,
        ) implies #[trigger] has_all(s, cols, b, false, asks, after.cols, row) by {
        assert forall|j: int| 0 <= j < asks.len() implies gives(
            s,
            cols,
            b,
            false,
            #[trigger] asks[j],
            super::meaning::stages::rows::at(row, place_of(after.cols, asks[j].name)),
        ) by {
            lemma_same_gives(
                s,
                full,
                cols,
                asks,
                a,
                b,
                j,
                super::meaning::stages::rows::at(row, place_of(after.cols, asks[j].name)),
            );
        }
    }
    if by.len() > 0 {
        assert forall|k: Seq<Text>|
            same_reads(
                s,
                full,
                cols,
                asks,
                #[trigger] members(rows, x, k, false),
                members(was, y, k, false),
            ) by {
            lemma_same_members(s, full, cols, asks, rows, was, x, y, k);
        }
        let ks = choose|ks: Seq<Seq<Text>>| #[trigger]
            all_groups(rows, x, by.len(), false, ks) && ks.len() == after.rows.len() && (forall|
                i: int,
                j: int,
            |
                0 <= i < j < ks.len() ==> !(super::meaning::stages::statistics::groups_order(
                    #[trigger] ks[i],
                    #[trigger] ks[j],
                    false,
                ) is After)) && forall|i: int|
                0 <= i < ks.len() ==> {
                    &&& super::meaning::stages::statistics::has_keys(
                        after.cols,
                        by,
                        #[trigger] ks[i],
                        after.rows[i],
                    )
                    &&& has_all(
                        s,
                        full,
                        members(rows, x, ks[i], false),
                        false,
                        asks,
                        after.cols,
                        after.rows[i],
                    )
                };
        assert(all_groups(was, y, by.len(), false, ks)) by {
            assert forall|k: Seq<Text>| #[trigger]
                ks.contains(k) <==> k.len() == by.len() && members(was, y, k, false).len() > 0 by {
                assert(same_reads(
                    s,
                    full,
                    cols,
                    asks,
                    members(rows, x, k, false),
                    members(was, y, k, false),
                ));
            }
        }
        assert forall|i: int| 0 <= i < ks.len() implies has_all(
            s,
            cols,
            members(was, y, #[trigger] ks[i], false),
            false,
            asks,
            after.cols,
            after.rows[i],
        ) by {
            assert(same_reads(
                s,
                full,
                cols,
                asks,
                members(rows, x, ks[i], false),
                members(was, y, ks[i], false),
            ));
        }
    }
}

/// The groups of the table that is filled are those that the command says of the events.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_fill_groups(
    s: Searched,
    by: Seq<Text>,
    asks: Seq<Asked>,
    v: Text,
    was: Seq<Record>,
    rows: Seq<Record>,
    after: Flow,
)
    requires
        told_groups(of_events(), by, asks),
        reads_no_key(by, asks),
        forall|j: int| 0 <= j < asks.len() ==> tstats_has(#[trigger] asks[j]),
        rows.len() == was.len(),
        forall|i: int| 0 <= i < rows.len() ==> refill_row(by, v, was[i], #[trigger] rows[i]),
        ({
            let full = texts_written(of_events(), by, false);
            grouped(
                s,
                full,
                rows,
                cells_of(s, full, by),
                by,
                asks,
                How { all: false, once: false, chart: false },
                after,
            )
        }),
    ensures
        grouped(
            s,
            of_events(),
            was,
            tstats_cells(s, by, None, Some(v)),
            by,
            asks,
            How { all: false, once: false, chart: false },
            after,
        ),
{
    hide(grouped);
    hide(same_read);
    hide(refill_row);
    hide(tstats_has);
    let (cols, full) = (of_events(), texts_written(of_events(), by, false));
    let (x, y) = (cells_of(s, full, by), tstats_cells(s, by, None, Some(v)));
    lemma_rows(s, by, asks, v, was, rows);
    assert(groups_layout(full, by, names_of(asks), after) && asks_honest(full, asks, after)) by {
        reveal(grouped);
    }
    lemma_same_layout(by, asks, after);
    lemma_alike_groups(s, full, cols, by, asks, x, y, was, rows, after);
}

/// The rows of the two tables are the same to the aggregates, and have the same keys.
#[verifier::spinoff_prover]
proof fn lemma_rows(
    s: Searched,
    by: Seq<Text>,
    asks: Seq<Asked>,
    v: Text,
    was: Seq<Record>,
    rows: Seq<Record>,
)
    requires
        told_groups(of_events(), by, asks),
        reads_no_key(by, asks),
        forall|j: int| 0 <= j < asks.len() ==> tstats_has(#[trigger] asks[j]),
        rows.len() == was.len(),
        forall|i: int| 0 <= i < rows.len() ==> refill_row(by, v, was[i], #[trigger] rows[i]),
    ensures
        same_reads(s, texts_written(of_events(), by, false), of_events(), asks, rows, was),
        forall|i: int|
            0 <= i < rows.len() ==> cells_of(s, texts_written(of_events(), by, false), by)(
                #[trigger] rows[i],
            ) == tstats_cells(s, by, None, Some(v))(was[i]),
{
    hide(refill_row);
    hide(told_groups);
    hide(same_read);
    hide(tstats_has);
    let (cols, full) = (of_events(), texts_written(of_events(), by, false));
    assert forall|i: int| 0 <= i < rows.len() implies same_read(
        s,
        full,
        cols,
        asks,
        #[trigger] rows[i],
        was[i],
    ) && cells_of(s, full, by)(rows[i]) == tstats_cells(s, by, None, Some(v))(was[i]) by {
        lemma_one_row(s, by, asks, v, was[i], rows[i]);
    }
}

/// What is known of the groups is the same.
#[verifier::spinoff_prover]
proof fn lemma_same_layout(by: Seq<Text>, asks: Seq<Asked>, after: Flow)
    requires
        told_groups(of_events(), by, asks),
        reads_no_key(by, asks),
        forall|j: int| 0 <= j < asks.len() ==> tstats_has(#[trigger] asks[j]),
        groups_layout(texts_written(of_events(), by, false), by, names_of(asks), after),
        asks_honest(texts_written(of_events(), by, false), asks, after),
    ensures
        groups_layout(of_events(), by, names_of(asks), after),
        asks_honest(of_events(), asks, after),
{
    hide(super::meaning::stages::statistics::honest);
    let (cols, full) = (of_events(), texts_written(of_events(), by, false));
    lemma_keys_filled(by, asks);
    lemma_columns(cols, by);
    assert forall|i: int| 0 <= i < by.len() implies known_of(full, #[trigger] by[i]).kind is Str
        == known_of(cols, by[i]).kind is Str && known_of(full, by[i]).evaluated == known_of(
        cols,
        by[i],
    ).evaluated by {
        assert(by.contains(by[i]));
    }
    assert forall|j: int| 0 <= j < asks.len() implies known_read(full, (#[trigger] asks[j]).of)
        == known_read(cols, asks[j].of) by {
        lemma_known_read(by, asks, j);
    }
}

// ---- What is ready
/// The table that is filled is ready to be grouped where the events are.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_fill_ready(
    whole: Whole,
    by: Seq<Text>,
    asks: Seq<Asked>,
    v: Text,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        told_groups(of_events(), by, asks),
        reads_no_key(by, asks),
        forall|j: int| 0 <= j < asks.len() ==> tstats_has(#[trigger] asks[j]),
        forall|g: Ground, f: Flow| #[trigger]
            may(g, f) ==> few_texts(asks_of(g, whole), of_events(), asks, f.rows) && fill_ready(
                asks_of(g, whole),
                by,
                asks,
                f.rows,
                v,
            ),
    ensures
        all_few(
            whole,
            texts_written(of_events(), by, false),
            by,
            asks,
            refills(of_events(), by, v, may),
        ),
{
    hide(refill_row);
    hide(told_groups);
    hide(few_texts);
    hide(fill_ready);
    hide(all_ready);
    hide(rows_reached);
    let (cols, full) = (of_events(), texts_written(of_events(), by, false));
    let more = refills(cols, by, v, may);
    assert(lists_settled(whole, full, asks, more)) by {
        assert forall|j: int| 0 <= j < asks.len() implies !((
        #[trigger] asks[j]).function is List) by {
            assert(tstats_has(asks[j]));
        }
    }
    assert forall|g: Ground, f: Flow| #[trigger] more(g, f) && f.cols == full implies few_texts(
        asks_of(g, whole),
        full,
        asks,
        f.rows,
    ) && all_ready(asks_of(g, whole), full, by, asks, f.rows) && rows_reached(
        asks_of(g, whole),
        full,
        asks,
        f.rows,
    ) by {
        let s = asks_of(g, whole);
        let was = choose|was: Flow| #[trigger]
            may(g, was) && was.cols == cols && f.cols == full && f.rows.len() == was.rows.len()
                && forall|i: int|
                0 <= i < f.rows.len() ==> refill_row(by, v, was.rows[i], #[trigger] f.rows[i]);
        lemma_one_ready(s, by, asks, v, was.rows, f.rows);
    }
}

/// A table is ready to be grouped where one that is the same to the aggregates and has the same keys
/// is.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_alike_ready(
    s: Searched,
    full: Layout,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    y: spec_fn(Record) -> Seq<Value>,
    was: Seq<Record>,
    rows: Seq<Record>,
)
    requires
        same_reads(s, full, cols, asks, rows, was),
        forall|i: int|
            0 <= i < rows.len() ==> cells_of(s, full, by)(#[trigger] rows[i]) == y(was[i]),
        forall|j: int| 0 <= j < asks.len() ==> !((#[trigger] asks[j]).of is Says),
        few_texts(s, cols, asks, was),
        forall|k: Seq<Text>, j: int|
            #![trigger members(was, y, k, false), asks[j]]
            0 <= j < asks.len() ==> is_ready(
                asks[j],
                held_in(s, cols, members(was, y, k, false), asks[j].of),
            ),
    ensures
        few_texts(s, full, asks, rows),
        all_ready(s, full, by, asks, rows),
        rows_reached(s, full, asks, rows),
{
    hide(same_read);
    hide(is_ready);
    hide(held_in);
    hide(members);
    let x = cells_of(s, full, by);
    assert forall|j: int| 0 <= j < asks.len() implies super::counted_said::texts_found(
        s,
        full,
        rows,
        (#[trigger] asks[j]).of,
    ).len() <= super::counted_said::most_values() by {
        lemma_same_held(s, full, cols, asks, rows, was, j);
    }
    assert forall|k: Seq<Text>, j: int| 0 <= j < asks.len() implies #[trigger] key_ready(
        s,
        full,
        by,
        asks[j],
        rows,
        k,
    ) by {
        lemma_same_members(s, full, cols, asks, rows, was, x, y, k);
        let (a, b) = (members(rows, x, k, false), members(was, y, k, false));
        lemma_same_held(s, full, cols, asks, a, b, j);
        assert(is_ready(asks[j], held_in(s, cols, b, asks[j].of)));
    }
}

/// One such table is.
#[verifier::spinoff_prover]
proof fn lemma_one_ready(
    s: Searched,
    by: Seq<Text>,
    asks: Seq<Asked>,
    v: Text,
    was: Seq<Record>,
    rows: Seq<Record>,
)
    requires
        told_groups(of_events(), by, asks),
        reads_no_key(by, asks),
        forall|j: int| 0 <= j < asks.len() ==> tstats_has(#[trigger] asks[j]),
        rows.len() == was.len(),
        forall|i: int| 0 <= i < rows.len() ==> refill_row(by, v, was[i], #[trigger] rows[i]),
        few_texts(s, of_events(), asks, was),
        fill_ready(s, by, asks, was, v),
    ensures
        few_texts(s, texts_written(of_events(), by, false), asks, rows),
        all_ready(s, texts_written(of_events(), by, false), by, asks, rows),
        rows_reached(s, texts_written(of_events(), by, false), asks, rows),
{
    hide(refill_row);
    hide(told_groups);
    hide(same_read);
    hide(is_ready);
    hide(held_in);
    hide(members);
    let (cols, full) = (of_events(), texts_written(of_events(), by, false));
    let (x, y) = (cells_of(s, full, by), tstats_cells(s, by, None, Some(v)));
    lemma_rows(s, by, asks, v, was, rows);
    assert forall|j: int| 0 <= j < asks.len() implies !((#[trigger] asks[j]).of is Says) by {
        assert(tstats_has(asks[j]));
    }
    lemma_alike_ready(s, full, cols, by, asks, y, was, rows);
}

} // verus!
