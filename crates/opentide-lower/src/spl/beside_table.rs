//! The plans of `eventstats`: what the table after says of each table before it.
//!
//! The aggregates stand beside the rows under the names of their columns where no row has one of
//! these, or each has a value to write ([`lemma_direct`]). Else they stand under names of the
//! module's own, and a `map` writes each that is there over the column, and drops them
//! ([`lemma_hidden`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::Scope;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, column as column_at, one, own as is_own};
use vstd::prelude::*;

use super::Lowering;
use super::beside_alike::{lemma_given_alike, lemma_ready_alike, lemma_seen_alike, rows_alike};
use super::beside_flow::{
    all_fit, beside_of, beside_ready, is_given_beside, is_window, lemma_beside_flow,
    lemma_given_flat, said_row, sits, sits_beside,
};
use super::beside_rows::{
    are_kept, beside_cols, full_row, is_always, is_full, lemma_beside_command, lemma_full_fits,
    lemma_seeming_row, merged, seems, told_beside, told_besides,
};
use super::beside_seen::{Seen, is_short, lemma_untied_loosely, seen_at, seen_of, untied};
use super::cells::{cell, is_plain_row, lemma_column_of, lemma_one_twice, lemma_reads_itself};
use super::columns::texts_of;
use super::counted::ask_columns;
use super::counted_flow::{asks_read, reads_texts};
use super::counted_gives::is_unordered;
use super::counted_said::is_told;
use super::counted_tests::Source;
use super::flows::{
    asks_of, cols_of, flows, is_among, is_given, is_row, is_run, lemma_mapped_flow,
    lemma_wider_flow, made_flow, names as plans_of, names_field, rows_in,
};
use super::held::Whole;
use super::mapped::{lemma_made_row, lemma_maps_made, made_row, maps, stays};
use super::meaning::stages::statistics::{Asked, all_asked, names_of};
use super::meaning::stages::{Flow, Searched, command};
use super::meaning::{Layout, column_of, may_have};
use super::pins::{
    flow_alike, is_read, lemma_alike_row, lemma_pinned_flow, lemma_pinned_keys, loosely, pins,
    row_alike, runs_by_none,
};
use super::plain::{Counts, Does, Stage};
use super::staged::{given, reached};
use super::table::{Running, Table};
use crate::form::Term;
use crate::form::Value as _;
use crate::made::says_plan;
use crate::told::plans::{Ground, ground, has_plans};
use crate::told::worth;

verus! {

// ---- What is said
/// Whether the rows of a table are such that an `eventstats` of them is proved.
pub(in crate::spl) open spec fn beside_in_reach(
    s: Searched,
    cols: Layout,
    counts: Counts,
    seen: Seen,
    rows: Seq<Record>,
) -> bool {
    counts.by matches Some(by) ==> {
        let asks = all_asked(counts.items@);
        &&& beside_ready(s, cols, texts_of(by@), asks, seen, rows)
        &&& forall|i: int| 0 <= i < rows.len() ==> are_kept(#[trigger] rows[i], asks)
    }
}

/// Whether a table is the window over another, whose keys and aggregates read `keys` and `terms`.
pub(in crate::spl) open spec fn is_beside_node(
    me: Lowering,
    pin: Table,
    mid: Table,
    by: Seq<Text>,
    asks: Seq<Asked>,
    names: Seq<Text>,
    keys: Seq<Term>,
    terms: Seq<Source>,
    seen: Seen,
) -> bool {
    &&& mid.order == pin.order
    &&& names.len() == asks.len()
    &&& keys.len() == by.len()
    &&& forall|k: int| 0 <= k < by.len() ==> reads_texts(me, pin, #[trigger] by[k], keys[k])
    &&& asks_read(me, pin, asks, terms)
    &&& forall|p: means::Plan| #[trigger]
        says_plan(mid.plan.formal(), p) ==> is_window(pin, by, asks, names, keys, terms, seen, p)
}

/// Whether the rows of a table stand as they did in another when these columns change.
pub(in crate::spl) open spec fn is_pin(from: Table, pin: Table, lost: Seq<Text>) -> bool {
    &&& cols_of(pin) == cols_of(from)
    &&& pins(from, pin) || pin == from
    &&& runs_by_none(pin.order, lost)
}

/// Whether the aggregates may stand under their own names at once.
pub(in crate::spl) open spec fn is_plain_write(cols: Layout, by: Seq<Text>, a: Asked) -> bool {
    !may_have(cols, a.name) || is_always(by, a)
}

/// No list function looks into a row of a table.
proof fn lemma_no_element(table: Table)
    ensures
        cols_of(table).elements == Map::<Text, Text>::empty(),
{
}

/// What is asked of an `eventstats` that is proved.
proof fn lemma_told(cols: Layout, stage: Stage, counts: Counts)
    requires
        told_besides(cols, stage, counts),
    ensures
        counts.by is Some,
        told_beside(cols, texts_of(counts.by->0@), all_asked(counts.items@)),
        names_of(all_asked(counts.items@)).no_duplicates(),
{
    reveal(told_besides);
}

// ---- The window
/// The table with its keys kept is what the table is, loosely.
proof fn lemma_pin_flow(
    me: Lowering,
    from: Table,
    pin: Table,
    lost: Seq<Text>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        is_pin(from, pin, lost),
    ensures
        flows(me, pin, loosely(may)),
{
    let some = loosely(may);
    if pins(from, pin) {
        lemma_pinned_flow(me, from, pin, may);
    } else {
        assert forall|g: Ground, f: Flow| #[trigger]
            may(g, f) && rows_in(g, me.whole(), f) implies some(g, f) by {
            assert(flow_alike(f, f));
        }
        lemma_wider_flow(me, pin, may, some);
    }
}

/// Whether the window's table has the rows of each table before it with the aggregates beside them.
#[verifier::opaque]
pub(in crate::spl) open spec fn window_flows(
    me: Lowering,
    cols: Layout,
    mid: Table,
    counts: Counts,
    names: Seq<Text>,
    seen: Seen,
    may: spec_fn(Ground, Flow) -> bool,
) -> bool {
    flows(
        me,
        mid,
        beside_of(
            me.whole(),
            cols,
            texts_of(counts.by->0@),
            all_asked(counts.items@),
            names,
            seen,
            cols_of(mid),
            loosely(may),
        ),
    )
}

/// Whether the window over a table stands for the first step of an `eventstats` that is proved.
#[verifier::opaque]
pub(in crate::spl) open spec fn window_stands(
    me: Lowering,
    from: Table,
    pin: Table,
    mid: Table,
    stage: Stage,
    counts: Counts,
    names: Seq<Text>,
    keys: Seq<Term>,
    terms: Seq<Source>,
    may: spec_fn(Ground, Flow) -> bool,
) -> bool {
    let (by, asks) = (texts_of(counts.by->0@), all_asked(counts.items@));
    &&& flows(me, from, may)
    &&& stage.does == Does::Counts(counts)
    &&& told_besides(cols_of(from), stage, counts)
    &&& reached(me.whole(), cols_of(from), stage, may)
    &&& seen_of(stage) is UpTo ==> from.order is By
    &&& is_pin(from, pin, names)
    &&& names.no_duplicates()
    &&& is_beside_node(me, pin, mid, by, asks, names, keys, terms, seen_of(stage))
}

/// What the window says.
#[verifier::spinoff_prover]
proof fn lemma_node_flow(
    me: Lowering,
    from: Table,
    pin: Table,
    mid: Table,
    stage: Stage,
    counts: Counts,
    names: Seq<Text>,
    keys: Seq<Term>,
    terms: Seq<Source>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        window_stands(me, from, pin, mid, stage, counts, names, keys, terms, may),
        all_fit(
            me.whole(),
            cols_of(from),
            texts_of(counts.by->0@),
            all_asked(counts.items@),
            names,
            cols_of(mid),
        ),
    ensures
        window_flows(me, cols_of(from), mid, counts, names, seen_of(stage), may),
{
    hide(cols_of);
    hide(beside_ready);
    hide(asks_read);
    hide(is_window);
    hide(pins);
    hide(runs_by_none);
    hide(all_fit);
    hide(row_alike);
    hide(untied);
    hide(is_told);
    hide(super::staged::in_reach);
    reveal(window_stands);
    let (whole, cols) = (me.whole(), cols_of(from));
    let (by, asks) = (texts_of(counts.by->0@), all_asked(counts.items@));
    let some = loosely(may);
    let seen = seen_of(stage);
    if seen is UpTo {
        assert(stage.name@ == "streamstats"@) by {
            reveal(told_besides);
        }
        lemma_untied_loosely(cols, may);
    }
    assert(seen is UpTo ==> pin.order is By) by {
        reveal(pins);
    }
    lemma_pin_flow(me, from, pin, names, may);
    lemma_told(cols, stage, counts);
    assert forall|g: Ground, f: Flow| #[trigger] some(g, f) && f.cols == cols implies beside_ready(
        asks_of(g, whole),
        cols,
        by,
        asks,
        seen,
        f.rows,
    ) by {
        let was = choose|was: Flow| #[trigger] may(g, was) && flow_alike(f, was);
        assert(super::staged::table_in_reach(asks_of(g, whole), cols, stage, was.rows));
        reveal(told_besides);
        assert(beside_ready(asks_of(g, whole), cols, by, asks, seen, was.rows));
        lemma_no_element(from);
        lemma_other_way(f.rows, was.rows);
        lemma_ready_alike(asks_of(g, whole), cols, by, asks, seen, was.rows, f.rows);
    }
    lemma_beside_flow(me, pin, mid, by, asks, names, keys, terms, seen, some);
    reveal(window_flows);
}

/// Rows that are alike are so both ways.
proof fn lemma_other_way(a: Seq<Record>, b: Seq<Record>)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> row_alike(#[trigger] a[i], b[i]),
    ensures
        rows_alike(a, b),
        rows_alike(b, a),
{
    assert forall|i: int| 0 <= i < b.len() implies row_alike(#[trigger] b[i], a[i]) by {
        assert(row_alike(a[i], b[i]));
    }
}

// ---- From the rows to the stage
/// What is given beside a row is given beside the same row of a table like it.
#[verifier::spinoff_prover]
proof fn lemma_full_was(
    g: Ground,
    whole: Whole,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    a: Seq<Record>,
    b: Seq<Record>,
    x: Record,
    y: Record,
    now: Record,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        told_beside(cols, by, asks),
        rows_alike(a, b),
        row_alike(x, y),
        is_row(g, whole, cols, x),
        is_row(g, whole, cols, y),
        is_full(asks_of(g, whole), cols, by, asks, a, x, now),
    ensures
        is_full(asks_of(g, whole), cols, by, asks, b, y, now),
{
    hide(is_row);
    hide(told_beside);
    hide(seems);
    hide(row_alike);
    hide(is_given_beside);
    hide(merged);
    let (s, n) = (asks_of(g, whole), asks.len());
    let said = choose|said: Seq<Value>| #[trigger]
        is_given_beside(s, cols, by, asks, a, x, said) && seems(now, full_row(x, asks, said, n));
    assert forall|j: int| 0 <= j < asks.len() implies is_unordered(
        (#[trigger] asks[j]).function,
    ) by {
        reveal(told_beside);
        assert(is_told(cols, asks[j]));
    }
    lemma_given_alike(s, cols, by, asks, a, b, x, y, said);
    lemma_full_fits(g, whole, cols, by, asks, a, x, said, n);
    lemma_full_fits(g, whole, cols, by, asks, b, y, said, n);
    assert(is_plain_row(full_row(y, asks, said, n))) by {
        reveal(is_row);
    }
    lemma_full_alike(asks, x, y, said, now);
}

/// A table whose rows are those of one that is allowed, each with what is given beside it, is
/// what the stage gives.
#[verifier::spinoff_prover]
proof fn lemma_stage_given(
    whole: Whole,
    stage: Stage,
    counts: Counts,
    first: bool,
    may: spec_fn(Ground, Flow) -> bool,
    g: Ground,
    was: Flow,
    f: Flow,
    after: Flow,
)
    requires
        stage.does == Does::Counts(counts),
        told_besides(was.cols, stage, counts),
        was.cols.elements == Map::<Text, Text>::empty(),
        reached(whole, was.cols, stage, may),
        may(g, was),
        flow_alike(f, was),
        rows_in(g, whole, f),
        rows_in(g, whole, after),
        ({
            let (by, asks) = (texts_of(counts.by->0@), all_asked(counts.items@));
            &&& after.cols == beside_cols(was.cols, by, asks, asks.len())
            &&& after.rows.len() == f.rows.len()
            &&& forall|i: int|
                0 <= i < f.rows.len() ==> is_full(
                    asks_of(g, whole),
                    was.cols,
                    by,
                    asks,
                    seen_at(asks_of(g, whole), was.cols, by, seen_of(stage), f.rows, i),
                    f.rows[i],
                    #[trigger] after.rows[i],
                )
        }),
    ensures
        given(whole, stage, first, may)(g, after),
{
    hide(asks_of);
    hide(is_row);
    hide(command);
    hide(told_beside);
    hide(beside_ready);
    hide(super::staged::in_reach);
    hide(is_full);
    hide(row_alike);
    hide(seen_at);
    hide(untied);
    let s = asks_of(g, whole);
    let seen = seen_of(stage);
    let cols = was.cols;
    let (by, asks) = (texts_of(counts.by->0@), all_asked(counts.items@));
    lemma_told(cols, stage, counts);
    assert(super::staged::table_in_reach(s, cols, stage, was.rows));
    assert(beside_in_reach(s, cols, counts, seen, was.rows)) by {
        reveal(told_besides);
    }
    lemma_other_way(f.rows, was.rows);
    assert forall|i: int| 0 <= i < was.rows.len() implies is_row(
        g,
        whole,
        cols,
        #[trigger] was.rows[i],
    ) by {
        assert(row_alike(was.rows[i], f.rows[i]));
        assert(is_row(g, whole, f.cols, f.rows[i]));
        lemma_alike_row(g, whole, cols, f.rows[i], was.rows[i]);
    }
    assert forall|i: int| 0 <= i < after.rows.len() implies is_full(
        s,
        cols,
        by,
        asks,
        seen_at(s, cols, by, seen, was.rows, i),
        was.rows[i],
        #[trigger] after.rows[i],
    ) by {
        assert(is_row(g, whole, f.cols, f.rows[i]));
        assert(is_row(g, whole, cols, was.rows[i]));
        assert(is_full(
            s,
            cols,
            by,
            asks,
            seen_at(s, cols, by, seen, f.rows, i),
            f.rows[i],
            after.rows[i],
        ));
        lemma_seen_alike(s, cols, by, seen, f.rows, was.rows, i);
        assert(row_alike(was.rows[i], f.rows[i]));
        assert(row_alike(f.rows[i], was.rows[i]));
        lemma_full_was(
            g,
            whole,
            cols,
            by,
            asks,
            seen_at(s, cols, by, seen, f.rows, i),
            seen_at(s, cols, by, seen, was.rows, i),
            f.rows[i],
            was.rows[i],
            after.rows[i],
        );
    }
    assert forall|i: int| 0 <= i < after.rows.len() implies is_row(
        g,
        whole,
        after.cols,
        #[trigger] after.rows[i],
    ) by {}
    lemma_beside_command(g, whole, stage, counts, first, was, after);
}

/// What seems a row with values beside it seems one like it with them.
proof fn lemma_full_alike(asks: Seq<Asked>, a: Record, b: Record, said: Seq<Value>, now: Record)
    requires
        row_alike(a, b),
        seems(now, full_row(a, asks, said, asks.len())),
        forall|j: int|
            0 <= j < asks.len() ==> cell(
                full_row(a, asks, said, asks.len()),
                column_of((#[trigger] asks[j]).name),
            ) == merged(a, asks[j], said[j]),
        forall|c: Text|
            (forall|j: int| 0 <= j < asks.len() ==> column_of((#[trigger] asks[j]).name) != c)
                ==> #[trigger] cell(full_row(a, asks, said, asks.len()), c) == cell(a, c),
        forall|j: int|
            0 <= j < asks.len() ==> cell(
                full_row(b, asks, said, asks.len()),
                column_of((#[trigger] asks[j]).name),
            ) == merged(b, asks[j], said[j]),
        forall|c: Text|
            (forall|j: int| 0 <= j < asks.len() ==> column_of((#[trigger] asks[j]).name) != c)
                ==> #[trigger] cell(full_row(b, asks, said, asks.len()), c) == cell(b, c),
        is_plain_row(full_row(b, asks, said, asks.len())),
    ensures
        seems(now, full_row(b, asks, said, asks.len())),
{
    let (x, y) = (full_row(a, asks, said, asks.len()), full_row(b, asks, said, asks.len()));
    assert forall|c: Text| #[trigger] is_read(c) implies cell(x, c) == cell(y, c) by {
        assert(cell(a, c) == cell(b, c));
        if exists|j: int| 0 <= j < asks.len() && column_of((#[trigger] asks[j]).name) == c {
            let j = choose|j: int| 0 <= j < asks.len() && column_of((#[trigger] asks[j]).name) == c;
            assert(merged(a, asks[j], said[j]) == merged(b, asks[j], said[j]));
        }
    }
}

// ---- Under their own names
/// A row with the aggregates in their own columns at once seems the full one.
#[verifier::spinoff_prover]
proof fn lemma_direct_row(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    rows: Seq<Record>,
    row: Record,
    said: Seq<Value>,
)
    requires
        is_row(g, of, cols, row),
        cols.elements == Map::<Text, Text>::empty(),
        told_beside(cols, by, asks),
        forall|j: int| 0 <= j < asks.len() ==> is_plain_write(cols, by, #[trigger] asks[j]),
        is_given_beside(asks_of(g, of), cols, by, asks, rows, row, said),
    ensures
        seems(said_row(row, ask_columns(asks), said), full_row(row, asks, said, asks.len())),
        is_row(
            g,
            of,
            beside_cols(cols, by, asks, asks.len()),
            said_row(row, ask_columns(asks), said),
        ),
{
    hide(is_row);
    hide(is_given_beside);
    let names = ask_columns(asks);
    lemma_columns_once(asks);
    assert(is_plain_row(row)) by {
        reveal(is_row);
    }
    lemma_given_flat(asks_of(g, of), cols, by, asks, names, rows, row, said);
    lemma_full_fits(g, of, cols, by, asks, rows, row, said, asks.len());
    let (now, full) = (said_row(row, names, said), full_row(row, asks, said, asks.len()));
    assert(is_plain_row(full)) by {
        reveal(is_row);
    }
    assert forall|c: Text| #[trigger] is_read(c) implies one(cell(now, c)) == one(cell(full, c))
        && (cell(now, c) is Missing <==> cell(full, c) is Missing) by {
        if names.contains(c) {
            let j = choose|j: int| 0 <= j < names.len() && names[j] == c;
            assert(c == column_of(asks[j].name));
            assert(is_plain_write(cols, by, asks[j]));
            super::beside_rows::lemma_plain_merged(g, of, cols, by, asks, rows, row, said, j);
            lemma_one_twice(said[j]);
        } else {
            assert forall|j: int| 0 <= j < asks.len() implies column_of((#[trigger] asks[j]).name)
                != c by {
                assert(names[j] == column_of(asks[j].name));
            }
        }
    }
    lemma_seeming_row(g, of, beside_cols(cols, by, asks, asks.len()), full, now);
}

/// The columns of the aggregates are each one.
pub(in crate::spl) proof fn lemma_columns_once(asks: Seq<Asked>)
    requires
        names_of(asks).no_duplicates(),
    ensures
        ask_columns(asks).no_duplicates(),
        ask_columns(asks).len() == asks.len(),
{
    let names = ask_columns(asks);
    assert forall|i: int, j: int|
        0 <= i < names.len() && 0 <= j < names.len() && i != j implies names[i] != names[j] by {
        lemma_column_of(asks[i].name, asks[j].name);
        assert(names_of(asks)[i] == asks[i].name);
        assert(names_of(asks)[j] == asks[j].name);
    }
}

/// What the window gives after one table is what the stage gives.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_direct_given(
    whole: Whole,
    stage: Stage,
    counts: Counts,
    first: bool,
    cols: Layout,
    after: Layout,
    may: spec_fn(Ground, Flow) -> bool,
    g: Ground,
    f: Flow,
)
    requires
        stage.does == Does::Counts(counts),
        told_besides(cols, stage, counts),
        cols.elements == Map::<Text, Text>::empty(),
        reached(whole, cols, stage, may),
        rows_in(g, whole, f),
        ({
            let (by, asks) = (texts_of(counts.by->0@), all_asked(counts.items@));
            &&& after == beside_cols(cols, by, asks, asks.len())
            &&& forall|j: int| 0 <= j < asks.len() ==> is_plain_write(cols, by, #[trigger] asks[j])
            &&& beside_of(
                whole,
                cols,
                by,
                asks,
                ask_columns(asks),
                seen_of(stage),
                after,
                loosely(may),
            )(g, f)
        }),
    ensures
        given(whole, stage, first, may)(g, f),
{
    hide(seen_at);
    hide(asks_of);
    hide(is_row);
    hide(reached);
    hide(told_beside);
    hide(given);
    hide(seems);
    hide(beside_cols);
    hide(row_alike);
    hide(is_given_beside);
    hide(said_row);
    hide(is_plain_write);
    let (by, asks) = (texts_of(counts.by->0@), all_asked(counts.items@));
    let names = ask_columns(asks);
    let s = asks_of(g, whole);
    let seen = seen_of(stage);
    lemma_told(cols, stage, counts);
    let some = loosely(may);
    let mid = choose|was: Flow| #[trigger]
        some(g, was) && was.cols == cols && f.cols == after && rows_in(g, whole, was)
            && sits_beside(s, cols, by, asks, names, seen, was.rows, f.rows);
    let was = choose|was: Flow| #[trigger] may(g, was) && flow_alike(mid, was);
    assert forall|i: int| 0 <= i < mid.rows.len() implies is_full(
        s,
        cols,
        by,
        asks,
        seen_at(s, cols, by, seen, mid.rows, i),
        mid.rows[i],
        #[trigger] f.rows[i],
    ) by {
        assert(sits(
            s,
            cols,
            by,
            asks,
            names,
            seen_at(s, cols, by, seen, mid.rows, i),
            mid.rows[i],
            f.rows[i],
        ));
        let said = choose|said: Seq<Value>| #[trigger]
            is_given_beside(
                s,
                cols,
                by,
                asks,
                seen_at(s, cols, by, seen, mid.rows, i),
                mid.rows[i],
                said,
            ) && f.rows[i] == said_row(mid.rows[i], names, said);
        assert(is_row(g, whole, mid.cols, mid.rows[i]));
        lemma_direct_row(
            g,
            whole,
            cols,
            by,
            asks,
            seen_at(s, cols, by, seen, mid.rows, i),
            mid.rows[i],
            said,
        );
    }
    lemma_stage_given(whole, stage, counts, first, may, g, was, mid, f);
}

/// A row with the aggregates in their own columns is one that an expression may be asked of.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(in crate::spl) proof fn lemma_direct_fit(
    whole: Whole,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        told_beside(cols, by, asks),
        forall|j: int| 0 <= j < asks.len() ==> is_plain_write(cols, by, #[trigger] asks[j]),
    ensures
        all_fit(whole, cols, by, asks, ask_columns(asks), beside_cols(cols, by, asks, asks.len())),
{
    hide(asks_of);
    hide(is_row);
    hide(told_beside);
    hide(is_given_beside);
    hide(said_row);
    hide(beside_cols);
    hide(is_plain_write);
    let names = ask_columns(asks);
    let after = beside_cols(cols, by, asks, asks.len());
    assert(all_fit(whole, cols, by, asks, names, after)) by {
        assert forall|g: Ground, rows: Seq<Record>, row: Record, said: Seq<Value>|
            is_row(g, whole, cols, row) && #[trigger] is_given_beside(
                asks_of(g, whole),
                cols,
                by,
                asks,
                rows,
                row,
                said,
            ) implies is_row(g, whole, after, said_row(row, names, said)) by {
            lemma_direct_row(g, whole, cols, by, asks, rows, row, said);
        }
    }
}

/// The window is the stage where the aggregates stand under their own names.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_direct(
    me: Lowering,
    from: Table,
    pin: Table,
    to: Table,
    stage: Stage,
    counts: Counts,
    first: bool,
    keys: Seq<Term>,
    terms: Seq<Source>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        stage.does == Does::Counts(counts),
        told_besides(cols_of(from), stage, counts),
        reached(me.whole(), cols_of(from), stage, may),
        seen_of(stage) is UpTo ==> from.order is By,
        ({
            let (cols, by) = (cols_of(from), texts_of(counts.by->0@));
            let asks = all_asked(counts.items@);
            let names = ask_columns(asks);
            &&& is_pin(from, pin, names)
            &&& is_beside_node(me, pin, to, by, asks, names, keys, terms, seen_of(stage))
            &&& cols_of(to) == beside_cols(cols, by, asks, asks.len())
            &&& forall|j: int| 0 <= j < asks.len() ==> is_plain_write(cols, by, #[trigger] asks[j])
        }),
    ensures
        flows(me, to, given(me.whole(), stage, first, may)),
{
    hide(is_row);
    hide(cols_of);
    hide(reached);
    hide(is_beside_node);
    hide(told_beside);
    hide(is_pin);
    hide(given);
    hide(beside_cols);
    hide(row_alike);
    hide(beside_of);
    hide(all_fit);
    hide(is_plain_write);
    hide(is_given_beside);
    hide(said_row);
    hide(loosely);
    let (whole, cols, after) = (me.whole(), cols_of(from), cols_of(to));
    let (by, asks) = (texts_of(counts.by->0@), all_asked(counts.items@));
    let names = ask_columns(asks);
    lemma_told(cols, stage, counts);
    lemma_no_element(from);
    lemma_columns_once(asks);
    lemma_direct_fit(whole, cols, by, asks);
    assert(window_stands(me, from, pin, to, stage, counts, names, keys, terms, may)) by {
        reveal(window_stands);
    }
    lemma_node_flow(me, from, pin, to, stage, counts, names, keys, terms, may);
    reveal(window_flows);
    let some = loosely(may);
    let less = beside_of(whole, cols, by, asks, names, seen_of(stage), after, some);
    let more = given(whole, stage, first, may);
    assert forall|g: Ground, f: Flow| #[trigger]
        less(g, f) && f.cols == after && rows_in(g, whole, f) implies more(g, f) by {
        lemma_direct_given(whole, stage, counts, first, cols, after, may, g, f);
    }
    lemma_wider_flow(me, to, less, more);
}

// ---- Under names of the module's own
/// What the `map` writes: each aggregate that is there, and else what was.
pub(in crate::spl) open spec fn writes_back(
    names: Seq<Text>,
    asks: Seq<Asked>,
    terms: Seq<Term>,
    set: Seq<(Text, formal::Json)>,
) -> bool {
    &&& terms.len() == asks.len() && set.len() == asks.len()
    &&& forall|j: int|
        0 <= j < asks.len() ==> (#[trigger] set[j]).0 == column_of(asks[j].name) && set[j].1
            == terms[j].formal()
    &&& forall|j: int, w: World, at: Scope|
        0 <= j < asks.len() ==> #[trigger] worth(
            w,
            terms[j],
            at,
            written_back(names, asks, at.row, j),
        )
}

/// What it writes in a column of a row.
pub(in crate::spl) open spec fn written_back(
    names: Seq<Text>,
    asks: Seq<Asked>,
    row: Record,
    j: int,
) -> Value {
    let new = one(column_at(Value::Map(row), names[j]));
    if new is Missing {
        one(column_at(Value::Map(row), column_of(asks[j].name)))
    } else {
        new
    }
}

/// What the `map` makes of a row.
pub(in crate::spl) open spec fn made_back(
    names: Seq<Text>,
    asks: Seq<Asked>,
    set: Seq<(Text, formal::Json)>,
    row: Record,
) -> Record {
    made_row(
        row,
        set,
        None,
        means::Naming { names, like: Seq::empty() },
        Seq::new(asks.len(), |j: int| written_back(names, asks, row, j)),
    )
}

/// Whether these are names of the module's own that no search reads.
pub open spec fn are_hidden(names: Seq<Text>) -> bool {
    &&& names.no_duplicates()
    &&& forall|j: int| 0 <= j < names.len() ==> !is_read(#[trigger] names[j])
}

/// A row with values under such names is one that an expression may be asked of, as it was.
proof fn lemma_hidden_fit(
    whole: Whole,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    names: Seq<Text>,
)
    requires
        are_hidden(names),
        names.len() == asks.len(),
    ensures
        all_fit(whole, cols, by, asks, names, cols),
{
    hide(asks_of);
    hide(is_given_beside);
    hide(is_row);
    assert forall|g: Ground, rows: Seq<Record>, row: Record, said: Seq<Value>|
        is_row(g, whole, cols, row) && #[trigger] is_given_beside(
            asks_of(g, whole),
            cols,
            by,
            asks,
            rows,
            row,
            said,
        ) implies is_row(g, whole, cols, said_row(row, names, said)) by {
        assert(is_plain_row(row)) by {
            reveal(is_row);
        }
        lemma_given_flat(asks_of(g, whole), cols, by, asks, names, rows, row, said);
        let now = said_row(row, names, said);
        assert forall|c: Text| #[trigger] is_read(c) implies cell(now, c) == cell(row, c) by {
            assert(!names.contains(c));
        }
        lemma_alike_row(g, whole, cols, row, now);
    }
}

/// What the `map` makes of a row with the aggregates beside it is the full row.
#[verifier::spinoff_prover]
proof fn lemma_back_row(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    names: Seq<Text>,
    rows: Seq<Record>,
    row: Record,
    said: Seq<Value>,
    set: Seq<(Text, formal::Json)>,
)
    requires
        is_row(g, of, cols, row),
        cols.elements == Map::<Text, Text>::empty(),
        told_beside(cols, by, asks),
        are_hidden(names),
        names.len() == asks.len(),
        is_given_beside(asks_of(g, of), cols, by, asks, rows, row, said),
        set.len() == asks.len(),
        forall|j: int| 0 <= j < asks.len() ==> (#[trigger] set[j]).0 == column_of(asks[j].name),
    ensures
        seems(
            made_back(names, asks, set, said_row(row, names, said)),
            full_row(row, asks, said, asks.len()),
        ),
        is_row(
            g,
            of,
            beside_cols(cols, by, asks, asks.len()),
            made_back(names, asks, set, said_row(row, names, said)),
        ),
{
    hide(is_row);
    hide(is_given_beside);
    let mid = said_row(row, names, said);
    let drop = means::Naming { names, like: Seq::empty() };
    let values = Seq::new(asks.len(), |j: int| written_back(names, asks, mid, j));
    assert(is_plain_row(row)) by {
        reveal(is_row);
    }
    lemma_given_flat(asks_of(g, of), cols, by, asks, names, rows, row, said);
    lemma_full_fits(g, of, cols, by, asks, rows, row, said, asks.len());
    let full = full_row(row, asks, said, asks.len());
    assert(is_plain_row(full)) by {
        reveal(is_row);
    }
    let all = ask_columns(asks);
    assert(names_of(asks).no_duplicates());
    lemma_columns_once(asks);
    assert forall|i: int, j: int| 0 <= i < j < set.len() implies (#[trigger] set[i]).0 != (
    #[trigger] set[j]).0 by {
        assert(all[i] == set[i].0 && all[j] == set[j].0);
    }
    assert forall|j: int| 0 <= j < asks.len() implies super::held::is_flat(
        one(#[trigger] values[j]),
    ) && values[j] == (if one(said[j]) is Missing {
        one(cell(row, column_of(asks[j].name)))
    } else {
        one(said[j])
    }) by {
        let c = column_of(asks[j].name);
        lemma_column_of(asks[j].name, asks[j].name);
        assert(is_read(c));
        assert(!names.contains(c));
        lemma_reads_itself(mid, names[j]);
        lemma_reads_itself(mid, c);
        lemma_one_twice(said[j]);
        lemma_one_twice(cell(row, c));
        assert(cell(mid, names[j]) == said[j]);
    }
    lemma_made_row(mid, set, None, drop, values);
    let now = made_row(mid, set, None, drop, values);
    assert forall|c: Text| #[trigger] is_read(c) implies one(cell(now, c)) == one(cell(full, c))
        && (cell(now, c) is Missing <==> cell(full, c) is Missing) by {
        if all.contains(c) {
            let j = choose|j: int| 0 <= j < all.len() && all[j] == c;
            assert(c == column_of(asks[j].name) && set[j].0 == c);
            super::beside_rows::lemma_there_both(g, of, cols, by, asks, rows, row, said, j);
            assert(cell(now, c) == values[j]);
        } else {
            assert forall|j: int| 0 <= j < asks.len() implies column_of((#[trigger] asks[j]).name)
                != c by {
                assert(all[j] == column_of(asks[j].name));
            }
            assert forall|j: int| 0 <= j < set.len() implies (#[trigger] set[j]).0 != c by {
                assert(column_of(asks[j].name) != c);
            }
            assert(!names.contains(c));
            assert(stays(None, drop, c)) by {
                assert(forall|i: int| 0 <= i < drop.names.len() ==> drop.names[i] != c);
            }
        }
    }
    lemma_seeming_row(g, of, beside_cols(cols, by, asks, asks.len()), full, now);
}

/// What the `map` makes of a row of the window is one of the table after.
#[verifier::spinoff_prover]
proof fn lemma_back_fits(
    g: Ground,
    whole: Whole,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    names: Seq<Text>,
    seen: Seen,
    set: Seq<(Text, formal::Json)>,
    may: spec_fn(Ground, Flow) -> bool,
    row: Record,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        told_beside(cols, by, asks),
        are_hidden(names),
        names.len() == asks.len(),
        set.len() == asks.len(),
        forall|j: int| 0 <= j < asks.len() ==> (#[trigger] set[j]).0 == column_of(asks[j].name),
        is_among(beside_of(whole, cols, by, asks, names, seen, cols, may), g, cols, row),
    ensures
        is_row(g, whole, beside_cols(cols, by, asks, asks.len()), made_back(names, asks, set, row)),
{
    hide(asks_of);
    hide(is_row);
    hide(told_beside);
    hide(beside_cols);
    hide(is_given_beside);
    hide(said_row);
    hide(seems);
    hide(seen_at);
    let s = asks_of(g, whole);
    let less = beside_of(whole, cols, by, asks, names, seen, cols, may);
    let f = choose|f: Flow| #[trigger] less(g, f) && f.cols == cols && f.rows.contains(row);
    let i = choose|i: int| 0 <= i < f.rows.len() && f.rows[i] == row;
    let was = choose|was: Flow| #[trigger]
        may(g, was) && was.cols == cols && f.cols == cols && rows_in(g, whole, was) && sits_beside(
            s,
            cols,
            by,
            asks,
            names,
            seen,
            was.rows,
            f.rows,
        );
    assert(sits(
        s,
        cols,
        by,
        asks,
        names,
        seen_at(s, cols, by, seen, was.rows, i),
        was.rows[i],
        f.rows[i],
    ));
    assert(is_row(g, whole, was.cols, was.rows[i]));
    let said = choose|said: Seq<Value>| #[trigger]
        is_given_beside(
            s,
            cols,
            by,
            asks,
            seen_at(s, cols, by, seen, was.rows, i),
            was.rows[i],
            said,
        ) && f.rows[i] == said_row(was.rows[i], names, said);
    lemma_back_row(
        g,
        whole,
        cols,
        by,
        asks,
        names,
        seen_at(s, cols, by, seen, was.rows, i),
        was.rows[i],
        said,
        set,
    );
}

/// What the `map` gives after one table is what the stage gives.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_back_given(
    whole: Whole,
    stage: Stage,
    counts: Counts,
    first: bool,
    cols: Layout,
    names: Seq<Text>,
    set: Seq<(Text, formal::Json)>,
    may: spec_fn(Ground, Flow) -> bool,
    g: Ground,
    f: Flow,
    r: Flow,
)
    requires
        stage.does == Does::Counts(counts),
        told_besides(cols, stage, counts),
        cols.elements == Map::<Text, Text>::empty(),
        reached(whole, cols, stage, may),
        are_hidden(names),
        ({
            let (by, asks) = (texts_of(counts.by->0@), all_asked(counts.items@));
            &&& names.len() == asks.len() && set.len() == asks.len()
            &&& forall|j: int|
                0 <= j < asks.len() ==> (#[trigger] set[j]).0 == column_of(asks[j].name)
            &&& r.cols == beside_cols(cols, by, asks, asks.len())
            &&& r.rows.len() == f.rows.len()
            &&& forall|i: int|
                0 <= i < f.rows.len() ==> #[trigger] r.rows[i] == made_back(
                    names,
                    asks,
                    set,
                    f.rows[i],
                )
            &&& beside_of(whole, cols, by, asks, names, seen_of(stage), cols, loosely(may))(g, f)
        }),
    ensures
        given(whole, stage, first, may)(g, r),
{
    hide(seen_at);
    hide(asks_of);
    hide(is_row);
    hide(reached);
    hide(told_beside);
    hide(given);
    hide(seems);
    hide(beside_cols);
    hide(row_alike);
    hide(is_given_beside);
    hide(said_row);
    hide(made_back);
    let (by, asks) = (texts_of(counts.by->0@), all_asked(counts.items@));
    let s = asks_of(g, whole);
    let seen = seen_of(stage);
    lemma_told(cols, stage, counts);
    let some = loosely(may);
    let old = choose|was: Flow| #[trigger]
        some(g, was) && was.cols == cols && f.cols == cols && rows_in(g, whole, was) && sits_beside(
            s,
            cols,
            by,
            asks,
            names,
            seen,
            was.rows,
            f.rows,
        );
    let was = choose|was: Flow| #[trigger] may(g, was) && flow_alike(old, was);
    assert forall|i: int| 0 <= i < old.rows.len() implies is_full(
        s,
        cols,
        by,
        asks,
        seen_at(s, cols, by, seen, old.rows, i),
        old.rows[i],
        #[trigger] r.rows[i],
    ) && is_row(g, whole, r.cols, r.rows[i]) by {
        assert(sits(
            s,
            cols,
            by,
            asks,
            names,
            seen_at(s, cols, by, seen, old.rows, i),
            old.rows[i],
            f.rows[i],
        ));
        let said = choose|said: Seq<Value>| #[trigger]
            is_given_beside(
                s,
                cols,
                by,
                asks,
                seen_at(s, cols, by, seen, old.rows, i),
                old.rows[i],
                said,
            ) && f.rows[i] == said_row(old.rows[i], names, said);
        assert(is_row(g, whole, old.cols, old.rows[i]));
        assert(r.rows[i] == made_back(names, asks, set, f.rows[i]));
        lemma_back_row(
            g,
            whole,
            cols,
            by,
            asks,
            names,
            seen_at(s, cols, by, seen, old.rows, i),
            old.rows[i],
            said,
            set,
        );
    }
    lemma_stage_given(whole, stage, counts, first, may, g, was, old, r);
}

/// What the `map` writes in each row, and the row it makes.
pub(in crate::spl) open spec fn back_values(names: Seq<Text>, asks: Seq<Asked>) -> spec_fn(
    Ground,
    Record,
) -> Seq<Value> {
    |g: Ground, row: Record| Seq::new(asks.len(), |j: int| written_back(names, asks, row, j))
}

pub(in crate::spl) open spec fn back_made(
    names: Seq<Text>,
    asks: Seq<Asked>,
    set: Seq<(Text, formal::Json)>,
) -> spec_fn(Ground, Record) -> Record {
    |g: Ground, row: Record| made_back(names, asks, set, row)
}

/// The `map` makes each row so.
#[verifier::spinoff_prover]
proof fn lemma_back_maps(
    me: Lowering,
    mid: Table,
    to: Table,
    asks: Seq<Asked>,
    names: Seq<Text>,
    back: Seq<Term>,
    set: Seq<(Text, formal::Json)>,
    less: spec_fn(Ground, Flow) -> bool,
)
    requires
        writes_back(names, asks, back, set),
        maps(
            to.plan.formal(),
            mid.plan.formal(),
            set,
            None,
            means::Naming { names, like: Seq::empty() },
        ),
    ensures
        forall|p: means::Plan| #[trigger]
            says_plan(to.plan.formal(), p) ==> super::flows::is_mapped(
                me,
                mid,
                to,
                less,
                back_made(names, asks, set),
                p,
            ),
{
    hide(is_row);
    hide(cols_of);
    hide(made_row);
    hide(written_back);
    hide(maps);
    hide(is_among);
    let values = back_values(names, asks);
    assert forall|w: World, here: Scope, i: int|
        has_plans(w, plans_of(me)) && is_row(ground(w), me.whole(), cols_of(mid), here.row)
            && is_among(less, ground(w), cols_of(mid), here.row) && 0 <= i
            < back.len() implies #[trigger] worth(
        w,
        back[i],
        here,
        values(ground(w), here.row)[i],
    ) by {
        assert(worth(w, back[i], here, written_back(names, asks, here.row, i)));
    }
    lemma_maps_made(
        me,
        mid,
        to,
        less,
        back,
        set,
        None,
        means::Naming { names, like: Seq::empty() },
        values,
        back_made(names, asks, set),
    );
}

/// Each row that the `map` makes is one of the table after.
#[verifier::spinoff_prover]
proof fn lemma_back_rows(
    me: Lowering,
    mid: Table,
    by: Seq<Text>,
    asks: Seq<Asked>,
    names: Seq<Text>,
    seen: Seen,
    set: Seq<(Text, formal::Json)>,
    some: spec_fn(Ground, Flow) -> bool,
)
    requires
        cols_of(mid).elements == Map::<Text, Text>::empty(),
        told_beside(cols_of(mid), by, asks),
        are_hidden(names),
        names.len() == asks.len(),
        set.len() == asks.len(),
        forall|j: int| 0 <= j < asks.len() ==> (#[trigger] set[j]).0 == column_of(asks[j].name),
    ensures
        forall|g: Ground, row: Record|
            is_given(
                me,
                mid,
                beside_of(me.whole(), cols_of(mid), by, asks, names, seen, cols_of(mid), some),
                g,
                row,
            ) ==> is_row(
                g,
                me.whole(),
                beside_cols(cols_of(mid), by, asks, asks.len()),
                #[trigger] back_made(names, asks, set)(g, row),
            ),
{
    hide(is_row);
    hide(cols_of);
    hide(told_beside);
    hide(beside_cols);
    hide(beside_of);
    hide(made_back);
    hide(is_among);
    let (whole, cols) = (me.whole(), cols_of(mid));
    let less = beside_of(whole, cols, by, asks, names, seen, cols, some);
    assert forall|g: Ground, row: Record| is_given(me, mid, less, g, row) implies is_row(
        g,
        whole,
        beside_cols(cols, by, asks, asks.len()),
        #[trigger] back_made(names, asks, set)(g, row),
    ) by {
        lemma_back_fits(g, whole, cols, by, asks, names, seen, set, some, row);
    }
}

/// Whether an `eventstats` that is proved may be written by such a `map`.
#[verifier::opaque]
pub(in crate::spl) open spec fn back_stands(
    whole: Whole,
    cols: Layout,
    after: Layout,
    stage: Stage,
    counts: Counts,
    names: Seq<Text>,
    set: Seq<(Text, formal::Json)>,
    may: spec_fn(Ground, Flow) -> bool,
) -> bool {
    let (by, asks) = (texts_of(counts.by->0@), all_asked(counts.items@));
    &&& stage.does == Does::Counts(counts)
    &&& told_besides(cols, stage, counts)
    &&& cols.elements == Map::<Text, Text>::empty()
    &&& reached(whole, cols, stage, may)
    &&& are_hidden(names)
    &&& names.len() == asks.len() && set.len() == asks.len()
    &&& forall|j: int| 0 <= j < asks.len() ==> (#[trigger] set[j]).0 == column_of(asks[j].name)
    &&& after == beside_cols(cols, by, asks, asks.len())
}

/// Each table that the `map` makes is the stage's.
#[verifier::spinoff_prover]
proof fn lemma_back_all(
    me: Lowering,
    cols: Layout,
    after: Layout,
    stage: Stage,
    counts: Counts,
    first: bool,
    names: Seq<Text>,
    set: Seq<(Text, formal::Json)>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        back_stands(me.whole(), cols, after, stage, counts, names, set, may),
    ensures
        ({
            let (by, asks) = (texts_of(counts.by->0@), all_asked(counts.items@));
            forall|g: Ground, f: Flow| #[trigger]
                beside_of(me.whole(), cols, by, asks, names, seen_of(stage), cols, loosely(may))(
                    g,
                    f,
                ) ==> given(me.whole(), stage, first, may)(
                    g,
                    made_flow(g, back_made(names, asks, set), after, f),
                )
        }),
{
    hide(reached);
    hide(given);
    hide(beside_cols);
    hide(beside_of);
    hide(loosely);
    hide(made_back);
    reveal(back_stands);
    let whole = me.whole();
    let (by, asks) = (texts_of(counts.by->0@), all_asked(counts.items@));
    let less = beside_of(whole, cols, by, asks, names, seen_of(stage), cols, loosely(may));
    let made = back_made(names, asks, set);
    assert forall|g: Ground, f: Flow| #[trigger] less(g, f) implies given(whole, stage, first, may)(
        g,
        made_flow(g, made, after, f),
    ) by {
        let r = made_flow(g, made, after, f);
        assert forall|i: int| 0 <= i < f.rows.len() implies #[trigger] r.rows[i] == made_back(
            names,
            asks,
            set,
            f.rows[i],
        ) by {
            assert(r.rows[i] == made(g, f.rows[i]));
        }
        lemma_back_given(whole, stage, counts, first, cols, names, set, may, g, f, r);
    }
}

/// The `map` after the window makes the stage's table.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_back_flow(
    me: Lowering,
    cols: Layout,
    pin: Table,
    mid: Table,
    to: Table,
    stage: Stage,
    counts: Counts,
    first: bool,
    names: Seq<Text>,
    back: Seq<Term>,
    set: Seq<(Text, formal::Json)>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        back_stands(me.whole(), cols, cols_of(to), stage, counts, names, set, may),
        cols.elements == Map::<Text, Text>::empty(),
        are_hidden(names),
        runs_by_none(pin.order, names),
        mid.order == pin.order,
        cols_of(mid) == cols,
        to.order == mid.order,
        ({
            let by = texts_of(counts.by->0@);
            let asks = all_asked(counts.items@);
            &&& names.len() == asks.len()
            &&& told_beside(cols, by, asks)
            &&& names_of(asks).no_duplicates()
            &&& runs_by_none(pin.order, ask_columns(asks))
            &&& cols_of(to) == beside_cols(cols, by, asks, asks.len())
            &&& writes_back(names, asks, back, set)
            &&& window_flows(me, cols, mid, counts, names, seen_of(stage), may)
            &&& maps(
                to.plan.formal(),
                mid.plan.formal(),
                set,
                None,
                means::Naming { names, like: Seq::empty() },
            )
        }),
    ensures
        flows(me, to, given(me.whole(), stage, first, may)),
{
    hide(all_asked);
    hide(column_of);
    hide(is_row);
    hide(cols_of);
    hide(told_beside);
    hide(given);
    hide(beside_cols);
    hide(is_given_beside);
    hide(made_row);
    hide(beside_of);
    hide(loosely);
    hide(written_back);
    hide(maps);
    hide(runs_by_none);
    hide(writes_back);
    hide(are_hidden);
    let (whole, after) = (me.whole(), cols_of(to));
    let (by, asks) = (texts_of(counts.by->0@), all_asked(counts.items@));
    let drop = means::Naming { names, like: Seq::empty() };
    reveal(window_flows);
    let some = loosely(may);
    let less = beside_of(whole, cols, by, asks, names, seen_of(stage), cols, some);
    let more = given(whole, stage, first, may);
    let values = back_values(names, asks);
    let made = back_made(names, asks, set);
    assert(set.len() == asks.len() && forall|j: int|
        0 <= j < asks.len() ==> (#[trigger] set[j]).0 == column_of(asks[j].name)) by {
        reveal(writes_back);
    }
    lemma_back_maps(me, mid, to, asks, names, back, set, less);
    lemma_back_rows(me, mid, by, asks, names, seen_of(stage), set, some);
    lemma_back_all(me, cols, after, stage, counts, first, names, set, may);
    lemma_order_stays(me, pin, mid, asks, names, set, less);
    lemma_mapped_flow(me, mid, to, made, less, more);
}

/// The window and the `map` after it are the stage.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(in crate::spl) proof fn lemma_hidden(
    me: Lowering,
    from: Table,
    pin: Table,
    mid: Table,
    to: Table,
    stage: Stage,
    counts: Counts,
    first: bool,
    names: Seq<Text>,
    keys: Seq<Term>,
    terms: Seq<Source>,
    back: Seq<Term>,
    set: Seq<(Text, formal::Json)>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        window_stands(me, from, pin, mid, stage, counts, names, keys, terms, may),
        are_hidden(names),
        names.len() == all_asked(counts.items@).len(),
        ({
            let (cols, by) = (cols_of(from), texts_of(counts.by->0@));
            let asks = all_asked(counts.items@);
            &&& runs_by_none(pin.order, ask_columns(asks))
            &&& cols_of(mid) == cols
            &&& cols_of(to) == beside_cols(cols, by, asks, asks.len())
            &&& to.order == mid.order && mid.order == pin.order
            &&& writes_back(names, asks, back, set)
            &&& maps(
                to.plan.formal(),
                mid.plan.formal(),
                set,
                None,
                means::Naming { names, like: Seq::empty() },
            )
        }),
    ensures
        flows(me, to, given(me.whole(), stage, first, may)),
{
    hide(all_asked);
    hide(column_of);
    hide(cols_of);
    hide(reached);
    hide(given);
    hide(beside_cols);
    hide(maps);
    hide(all_fit);
    hide(writes_back);
    hide(runs_by_none);
    let (whole, cols) = (me.whole(), cols_of(from));
    let (by, asks) = (texts_of(counts.by->0@), all_asked(counts.items@));
    lemma_no_element(from);
    lemma_hidden_fit(whole, cols, by, asks, names);
    lemma_node_flow(me, from, pin, mid, stage, counts, names, keys, terms, may);
    assert(runs_by_none(pin.order, names) && stage.does == Does::Counts(counts) && told_besides(
        cols,
        stage,
        counts,
    ) && reached(whole, cols, stage, may)) by {
        reveal(window_stands);
    }
    lemma_told(cols, stage, counts);
    assert(back_stands(whole, cols, cols_of(to), stage, counts, names, set, may)) by {
        reveal(back_stands);
        reveal(writes_back);
    }
    lemma_back_flow(me, cols, pin, mid, to, stage, counts, first, names, back, set, may);
}

/// The columns that the order reads are those that were there.
#[verifier::spinoff_prover]
proof fn lemma_order_stays(
    me: Lowering,
    pin: Table,
    mid: Table,
    asks: Seq<Asked>,
    names: Seq<Text>,
    set: Seq<(Text, formal::Json)>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        mid.order == pin.order,
        runs_by_none(pin.order, ask_columns(asks)),
        runs_by_none(pin.order, names),
        names_of(asks).no_duplicates(),
        set.len() == asks.len(),
        names.len() == asks.len(),
        forall|j: int| 0 <= j < asks.len() ==> (#[trigger] set[j]).0 == column_of(asks[j].name),
    ensures
        mid.order matches Running::By(keys) ==> forall|g: Ground, row: Record, k: int, name: Text|
            is_given(me, mid, may, g, row) && 0 <= k < keys@.len() && names_field(
                (#[trigger] keys@[k]).0.formal(),
                name,
            ) ==> column_at(Value::Map(#[trigger] back_made(names, asks, set)(g, row)), name)
                == #[trigger] column_at(Value::Map(row), name),
{
    hide(made_row);
    let drop = means::Naming { names, like: Seq::empty() };
    let values = back_values(names, asks);
    let made = back_made(names, asks, set);
    if let Running::By(keys) = mid.order {
        assert forall|g: Ground, row: Record, k: int, n: Text|
            is_given(me, mid, may, g, row) && 0 <= k < keys@.len() && names_field(
                (#[trigger] keys@[k]).0.formal(),
                n,
            ) implies column_at(Value::Map(#[trigger] made(g, row)), n) == #[trigger] column_at(
            Value::Map(row),
            n,
        ) by {
            let all = ask_columns(asks);
            lemma_columns_once(asks);
            assert(is_plain_row(row));
            assert forall|i: int, j: int| 0 <= i < j < set.len() implies (#[trigger] set[i]).0 != (
            #[trigger] set[j]).0 by {
                assert(all[i] == set[i].0 && all[j] == set[j].0);
            }
            assert forall|j: int| 0 <= j < set.len() implies super::held::is_flat(
                one(#[trigger] values(g, row)[j]),
            ) by {
                lemma_reads_itself(row, names[j]);
                lemma_reads_itself(row, column_of(asks[j].name));
                lemma_one_twice(cell(row, names[j]));
                lemma_one_twice(cell(row, column_of(asks[j].name)));
            }
            lemma_made_row(row, set, None, drop, values(g, row));
            assert forall|j: int| 0 <= j < set.len() implies (#[trigger] set[j]).0 != n by {
                assert(all[j] == set[j].0);
                assert(!names_field(keys@[k].0.formal(), all[j]));
            }
            assert(stays(None, drop, n)) by {
                assert forall|i: int| 0 <= i < names.len() implies names[i] != n by {
                    assert(!names_field(keys@[k].0.formal(), names[i]));
                }
            }
            lemma_reads_itself(row, n);
            lemma_reads_itself(made(g, row), n);
        }
    }
}

} // verus!
