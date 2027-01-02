//! `chart` of the aggregates that `stats` is proved of, by one field or by none: `chart count by h`,
//! `chart avg(x) over h`, `chart count`.
//!
//! What is proved: the table has what the meaning's `chart` gives, a row for each key in the order
//! of [`chart_order`](super::meaning::stages::statistics::chart_order), which a module leaves open.
//!
//! Left out of what is said, by name ([`told_chart`], [`chart_in_reach`]):
//! - two keys, whose second makes the columns;
//! - every option (`limit`, `useother`, `dedup_splitvals`, …), and a `where`;
//! - a key that is a time;
//! - `chart` at the start of a search;
//! - a `chart` whose order of rows a later stage goes by ([`order_read`]), and each `chart` of a
//!   subsearch, whose order what is around it may go by: both are lowered with the order in them
//!   (`mixed::charted`);
//! - a table where an aggregate of numbers reads a value that is none
//!   ([`chart_spoils`](super::meaning::stages::statistics::chart_spoils));
//! - and what [`told_stats`](super::counted::told_stats) leaves out of the aggregates.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Table as Tuples, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::charted_order::lemma_chart_places;
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
#[cfg(verus_keep_ghost)]
use super::counted::stats_in_reach;
#[cfg(verus_keep_ghost)]
use super::counted::{all_tested, asked_all, clocked_as, grouped_as, is_plain_item};
use super::counted::{are_asks, are_keys, grouped, read_all, tests};
#[cfg(verus_keep_ghost)]
use super::counted::{lemma_items_said, lemma_lasting, lemma_no_clock, told_stats};
#[cfg(verus_keep_ghost)]
use super::counted_flow::{
    all_few, asks_read, groups_of, is_groups, lemma_groups_flow, reads_texts,
};
#[cfg(verus_keep_ghost)]
use super::counted_hours::reads_key;
#[cfg(verus_keep_ghost)]
use super::counted_lists::lists_settled;
#[cfg(verus_keep_ghost)]
use super::counted_said::{clocked_cols, grouped_cols, said_asks, told_groups};
#[cfg(verus_keep_ghost)]
use super::counted_said::{has_clock, keyed_groups};
#[cfg(verus_keep_ghost)]
use super::counted_table::{all_ready, few_texts};
#[cfg(verus_keep_ghost)]
use super::counted_tests::{Source, rows_reached};
#[cfg(verus_keep_ghost)]
use super::counted_turns::turns_known;
#[cfg(verus_keep_ghost)]
use super::expression::cut_free;
#[cfg(verus_keep_ghost)]
use super::flows::{
    as_told, asks_of, cols_of, flow_in, flowing, flows, lemma_a_flow, may_run, names, order_known,
};
#[cfg(verus_keep_ghost)]
use super::flows::{goes_on, lemma_aside_goes_on, lemma_flows_on, lemma_goes_on_same};
#[cfg(verus_keep_ghost)]
use super::held::Whole;
#[cfg(verus_keep_ghost)]
use super::laid::{laid, lemma_stats_layout};
#[cfg(verus_keep_ghost)]
use super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::at;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::option;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::shown_only;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{
    Asked, How, all_asked, all_groups, asks_honest, cells_of, chart_spoils, copies_made_text,
    grouped as grouped_rows, groups_layout, groups_order, has_all, has_keys, honest, members,
    names_of, only_has, said_again,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{
    Function, asked, chart_keys, items_said, keys_said, lasting,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched, command};
#[cfg(verus_keep_ghost)]
use super::meaning::values::typing::refused;
#[cfg(verus_keep_ghost)]
use super::meaning::{can_hold, known_of, place_of};
use super::plain::Does;
use super::plain::{Counts, Item, Pipeline, Stage};
#[cfg(verus_keep_ghost)]
use super::staged::stage_said;
#[cfg(verus_keep_ghost)]
use super::staged::{given, reached, runs_for, stands, table_in_reach, told_stage};
#[cfg(verus_keep_ghost)]
use super::stopped::{carries, has_no_element};
#[cfg(verus_keep_ghost)]
use super::table::Column;
use super::table::{Running, Table};
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, lemma_table_less, table_of};

verus! {

/// The fields that a `chart` groups by: after `over`, then after `by`.
pub(in crate::spl) open spec fn chart_by(counts: Counts) -> Seq<Text> {
    counts.over@.map_values(|n: Option<String>| n->0@) + texts_of(counts.by->0@)
}

/// Whether it groups by one field or by none.
pub(in crate::spl) open spec fn one_key(counts: Counts) -> bool {
    counts.by matches Some(by) && {
        ||| counts.over@.len() == 0 && by@.len() <= 1
        ||| counts.over@.len() == 1 && counts.over@[0] is Some && by@.len() == 0
    }
}

/// What a `chart` that is proved asks.
#[verifier::opaque]
pub(in crate::spl) open spec fn chart_asks(cols: Layout, of: Stage, counts: Counts) -> bool {
    &&& of.options@.len() == 0 && !counts.has_where
    &&& counts.items@.len() > 0
    &&& forall|i: int| 0 <= i < counts.items@.len() ==> is_plain_item(#[trigger] counts.items@[i])
    &&& forall|i: int|
        0 <= i < counts.items@.len() ==> !#[trigger] said_again(all_asked(counts.items@), i)
    &&& one_key(counts)
    &&& keyed_groups(cols, chart_by(counts), all_asked(counts.items@))
    &&& !has_clock(cols, chart_by(counts))
}

/// Whether something is said of a `chart`.
pub(in crate::spl) open spec fn told_chart(cols: Layout, of: Stage, counts: Counts) -> bool {
    of.name@ == "chart"@ && chart_asks(cols, of, counts)
}

/// Whether the rows of a table are those that a `chart` is proved for: as for `stats`, and no
/// aggregate of numbers reads a value that is none.
pub(in crate::spl) open spec fn chart_in_reach(
    s: Searched,
    cols: Layout,
    counts: Counts,
    rows: Seq<Record>,
) -> bool {
    let (by, asks) = (chart_by(counts), all_asked(counts.items@));
    &&& few_texts(s, cols, asks, rows)
    &&& rows_reached(s, cols, asks, rows)
    &&& all_ready(s, cols, by, asks, rows)
    &&& !chart_spoils(s, Flow { rows, cols }, asks)
}

/// The rows of a table in some places.
pub(in crate::spl) open spec fn moved(f: Flow, p: Seq<int>) -> Flow {
    Flow { rows: p.map_values(|i: int| f.rows[i]), cols: f.cols }
}

/// The table that `stats` would give of these groups is one that `chart` may give, its rows in
/// other places.
#[verifier::spinoff_prover]
proof fn lemma_reorder(
    s: Searched,
    cols: Layout,
    rows: Seq<Record>,
    by: Seq<Text>,
    asks: Seq<Asked>,
    after: Flow,
) -> (p: Seq<int>)
    requires
        by.len() <= 1,
        grouped_rows(
            s,
            cols,
            rows,
            cells_of(s, cols, by),
            by,
            asks,
            How { all: false, once: false, chart: false },
            after,
        ),
    ensures
        is_order(p, after.rows.len()),
        grouped_rows(
            s,
            cols,
            rows,
            cells_of(s, cols, by),
            by,
            asks,
            How { all: false, once: false, chart: true },
            moved(after, p),
        ),
{
    hide(has_all);
    hide(has_keys);
    hide(only_has);
    hide(members);
    hide(groups_order);
    hide(honest);
    hide(cells_of);
    hide(all_groups);
    hide(groups_layout);
    hide(asks_honest);
    let cells = cells_of(s, cols, by);
    let n = after.rows.len();
    if by.len() == 0 {
        let p = Seq::new(n, |i: int| i);
        assert(moved(after, p).rows =~= after.rows);
        assert(moved(after, p) == after);
        assert(grouped_rows(
            s,
            cols,
            rows,
            cells,
            by,
            asks,
            How { all: false, once: false, chart: true },
            moved(after, p),
        ));
        p
    } else {
        let ks = choose|ks: Seq<Seq<Text>>| #[trigger]
            all_groups(rows, cells, by.len(), false, ks) && ks.len() == after.rows.len() && (forall|
                i: int,
                j: int,
            |
                0 <= i < j < ks.len() ==> !(groups_order(
                    #[trigger] ks[i],
                    #[trigger] ks[j],
                    false,
                ) is After)) && forall|i: int|
                0 <= i < ks.len() ==> {
                    &&& has_keys(after.cols, by, #[trigger] ks[i], after.rows[i])
                    &&& has_all(
                        s,
                        cols,
                        members(rows, cells, ks[i], false),
                        false,
                        asks,
                        after.cols,
                        after.rows[i],
                    )
                };
        lemma_one_each(rows, cells, by.len(), ks);
        let p = lemma_chart_places(ks);
        let after2 = moved(after, p);
        let ks2 = p.map_values(|i: int| ks[i]);
        lemma_moved_keys(rows, cells, by.len(), ks, p);
        assert forall|i: int, j: int| 0 <= i < j < ks2.len() implies !(groups_order(
            #[trigger] ks2[i],
            #[trigger] ks2[j],
            true,
        ) is After) by {
            assert(ks2[i] == ks[p[i]] && ks2[j] == ks[p[j]]);
        }
        assert forall|i: int| 0 <= i < ks2.len() implies {
            &&& has_keys(after2.cols, by, #[trigger] ks2[i], after2.rows[i])
            &&& has_all(
                s,
                cols,
                members(rows, cells, ks2[i], false),
                false,
                asks,
                after2.cols,
                after2.rows[i],
            )
        } by {
            assert(has_keys(after.cols, by, ks[p[i]], after.rows[p[i]]));
        }
        lemma_moved_columns(cols, by, asks, after, p);
        assert(all_groups(rows, cells, by.len(), false, ks2) && ks2.len() == after2.rows.len());
        let how = How { all: false, once: false, chart: true };
        assert(groups_layout(cols, by, names_of(asks), after2));
        assert(asks_honest(cols, asks, after2));
        assert(forall|i: int|
            0 <= i < after2.rows.len() ==> only_has(
                after2.cols,
                #[trigger] after2.rows[i],
                by + names_of(asks),
            ));
        assert(all_groups(rows, cells, by.len(), how.once, ks2));
        assert(forall|i: int, j: int|
            0 <= i < j < ks2.len() ==> !(groups_order(
                #[trigger] ks2[i],
                #[trigger] ks2[j],
                how.chart,
            ) is After));
        assert(forall|i: int|
            0 <= i < ks2.len() ==> {
                &&& has_keys(after2.cols, by, #[trigger] ks2[i], after2.rows[i])
                &&& has_all(
                    s,
                    cols,
                    members(rows, cells, ks2[i], how.once),
                    how.all,
                    asks,
                    after2.cols,
                    after2.rows[i],
                )
            });
        assert(grouped_rows(s, cols, rows, cells, by, asks, how, after2));
        p
    }
}

/// Each of the keys of all groups has as many as there are fields.
proof fn lemma_one_each(
    rows: Seq<Record>,
    cells: spec_fn(Record) -> Seq<Value>,
    n: nat,
    ks: Seq<Seq<Text>>,
)
    requires
        all_groups(rows, cells, n, false, ks),
    ensures
        forall|i: int| 0 <= i < ks.len() ==> (#[trigger] ks[i]).len() == n,
{
    hide(members);
    assert forall|i: int| 0 <= i < ks.len() implies (#[trigger] ks[i]).len() == n by {
        assert(ks.contains(ks[i]));
    }
}

/// The keys of all groups are so in any places.
#[verifier::spinoff_prover]
proof fn lemma_moved_keys(
    rows: Seq<Record>,
    cells: spec_fn(Record) -> Seq<Value>,
    n: nat,
    ks: Seq<Seq<Text>>,
    p: Seq<int>,
)
    requires
        all_groups(rows, cells, n, false, ks),
        is_order(p, ks.len()),
        forall|i: int| 0 <= i < ks.len() ==> #[trigger] p.contains(i),
    ensures
        all_groups(rows, cells, n, false, p.map_values(|i: int| ks[i])),
{
    hide(members);
    let ks2 = p.map_values(|i: int| ks[i]);
    assert forall|i: int, j: int| 0 <= i < ks2.len() && 0 <= j < ks2.len() && i != j implies ks2[i]
        != ks2[j] by {
        if i < j {
            assert(p[i] != p[j]);
        } else {
            assert(p[j] != p[i]);
        }
    }
    assert forall|k: Seq<Text>| #[trigger] ks2.contains(k) <==> ks.contains(k) by {
        if ks2.contains(k) {
            let i = choose|i: int| 0 <= i < ks2.len() && ks2[i] == k;
            assert(ks[p[i]] == k);
        }
        if ks.contains(k) {
            let i = choose|i: int| 0 <= i < ks.len() && ks[i] == k;
            assert(p.contains(i));
            let j = choose|j: int| 0 <= j < p.len() && p[j] == i;
            assert(ks2[j] == k);
        }
    }
    assert forall|k: Seq<Text>| #[trigger]
        ks2.contains(k) <==> k.len() == n && members(rows, cells, k, false).len() > 0 by {
        assert(ks2.contains(k) <==> ks.contains(k));
    }
}

/// What is said of the columns of groups is said of them in any places.
#[verifier::spinoff_prover]
proof fn lemma_moved_columns(
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    after: Flow,
    p: Seq<int>,
)
    requires
        groups_layout(cols, by, names_of(asks), after),
        asks_honest(cols, asks, after),
        forall|i: int|
            0 <= i < after.rows.len() ==> only_has(
                after.cols,
                #[trigger] after.rows[i],
                by + names_of(asks),
            ),
        is_order(p, after.rows.len()),
    ensures
        groups_layout(cols, by, names_of(asks), moved(after, p)),
        asks_honest(cols, asks, moved(after, p)),
        forall|i: int|
            0 <= i < moved(after, p).rows.len() ==> only_has(
                moved(after, p).cols,
                #[trigger] moved(after, p).rows[i],
                by + names_of(asks),
            ),
{
    hide(honest);
    hide(only_has);
    let after2 = moved(after, p);
    assert forall|i: int| 0 <= i < after2.rows.len() implies only_has(
        after2.cols,
        #[trigger] after2.rows[i],
        by + names_of(asks),
    ) by {
        assert(after2.rows[i] == after.rows[p[i]]);
    }
    assert forall|i: int| 0 <= i < by.len() implies honest(
        known_of(after2.cols, #[trigger] by[i]),
        known_of(cols, by[i]).kind is Str,
        known_of(cols, by[i]).evaluated,
        after2.rows,
        place_of(after2.cols, by[i]),
    ) by {
        lemma_honest_moved(
            known_of(after.cols, by[i]),
            known_of(cols, by[i]).kind is Str,
            known_of(cols, by[i]).evaluated,
            after,
            p,
            place_of(after.cols, by[i]),
        );
    }
    assert forall|j: int| 0 <= j < asks.len() implies honest(
        known_of(after2.cols, (#[trigger] asks[j]).name),
        copies_made_text(cols, asks[j]),
        false,
        after2.rows,
        place_of(after2.cols, asks[j].name),
    ) by {
        lemma_honest_moved(
            known_of(after.cols, asks[j].name),
            copies_made_text(cols, asks[j]),
            false,
            after,
            p,
            place_of(after.cols, asks[j].name),
        );
    }
}

/// What is said of a column is said of it in any places.
proof fn lemma_honest_moved(
    of: Column,
    text: bool,
    evaluated: bool,
    f: Flow,
    p: Seq<int>,
    place: Text,
)
    requires
        honest(of, text, evaluated, f.rows, place),
        is_order(p, f.rows.len()),
    ensures
        honest(of, text, evaluated, moved(f, p).rows, place),
{
    assert forall|i: int| 0 <= i < moved(f, p).rows.len() implies can_hold(
        of,
        at(#[trigger] moved(f, p).rows[i], place),
    ) by {
        assert(moved(f, p).rows[i] == f.rows[p[i]]);
    }
}

/// Whether the rows are grouped as the stage asks.
#[verifier::opaque]
spec fn made_so(
    me: Lowering,
    from: Table,
    sorted: Table,
    counts: Counts,
    keys: Seq<Term>,
    terms: Seq<Source>,
) -> bool {
    clocked_as(me, from, sorted, chart_by(counts), all_asked(counts.items@), keys, terms)
}

/// What the meaning says of a `chart` that is proved.
#[verifier::spinoff_prover]
proof fn lemma_chart_command(s: Searched, of: Stage, counts: Counts, before: Flow, after: Flow)
    requires
        of.does == Does::Counts(counts),
        told_chart(before.cols, of, counts),
        !chart_spoils(s, before, all_asked(counts.items@)),
        grouped_rows(
            s,
            before.cols,
            before.rows,
            cells_of(s, before.cols, chart_by(counts)),
            chart_by(counts),
            all_asked(counts.items@),
            How { all: false, once: false, chart: true },
            after,
        ),
    ensures
        command(s, of, false, before, after),
{
    hide(grouped_rows);
    hide(keyed_groups);
    hide(chart_spoils);
    hide(refused);
    hide(asked);
    hide(is_plain_item);
    reveal(chart_asks);
    let (items, by) = (counts.items@, chart_by(counts));
    let asks = all_asked(items);
    lemma_lasting(asks);
    assert(option(of, "dedup_splitvals"@) is None);
    assert(said_asks(before.cols, by, asks) && keys_said(by)) by {
        reveal(keyed_groups);
    }
    lemma_items_said(before.cols, items, by);
    assert(chart_keys(counts) == Some(by));
    assert("chart"@ != "stats"@) by {
        reveal_strlit("chart");
        reveal_strlit("stats");
        assert("chart"@[0] == 'c' && "stats"@[0] == 's');
    }
}

/// Each table that is allowed has few texts enough.
#[verifier::spinoff_prover]
proof fn lemma_chart_few(
    whole: Whole,
    cols: Layout,
    of: Stage,
    counts: Counts,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        of.does == Does::Counts(counts),
        of.name@ == "chart"@,
        reached(whole, cols, of, may),
    ensures
        all_few(whole, cols, chart_by(counts), all_asked(counts.items@), may),
{
    hide(few_texts);
    hide(all_ready);
    hide(rows_reached);
    hide(chart_spoils);
    hide(super::staged::in_reach);
    hide(lists_settled);
    hide(stats_in_reach);
    let (by, asks) = (chart_by(counts), all_asked(counts.items@));
    assert forall|g: Ground, f: Flow| #[trigger] may(g, f) && f.cols == cols implies few_texts(
        asks_of(g, whole),
        cols,
        asks,
        f.rows,
    ) && all_ready(asks_of(g, whole), cols, by, asks, f.rows) && rows_reached(
        asks_of(g, whole),
        cols,
        asks,
        f.rows,
    ) by {
        assert(table_in_reach(asks_of(g, whole), cols, of, f.rows));
    }
}

/// A table of Splunk's groups is one that the command allows, its rows in other places.
#[verifier::spinoff_prover]
proof fn lemma_chart_given(
    whole: Whole,
    cols: Layout,
    of: Stage,
    counts: Counts,
    may: spec_fn(Ground, Flow) -> bool,
    g: Ground,
    f: Flow,
)
    requires
        of.does == Does::Counts(counts),
        told_chart(cols, of, counts),
        reached(whole, cols, of, may),
        groups_of(whole, cols, chart_by(counts), all_asked(counts.items@), may)(g, f),
    ensures
        exists|p: Seq<int>|
            is_order(p, f.rows.len()) && given(whole, of, false, may)(g, #[trigger] moved(f, p)),
{
    hide(grouped_rows);
    hide(command);
    hide(few_texts);
    hide(all_ready);
    hide(rows_reached);
    hide(chart_spoils);
    hide(super::staged::in_reach);
    hide(lists_settled);
    hide(stats_in_reach);
    let (by, asks) = (chart_by(counts), all_asked(counts.items@));
    assert(by.len() <= 1) by {
        reveal(chart_asks);
    }
    let s = asks_of(g, whole);
    let before = choose|before: Flow| #[trigger]
        may(g, before) && before.cols == cols && grouped_rows(
            s,
            cols,
            before.rows,
            cells_of(s, cols, by),
            by,
            asks,
            How { all: false, once: false, chart: false },
            f,
        );
    assert(table_in_reach(s, cols, of, before.rows));
    assert(before == (Flow { rows: before.rows, cols }));
    let p = lemma_reorder(s, cols, before.rows, by, asks, f);
    lemma_chart_command(s, of, counts, before, moved(f, p));
    assert(may(g, before));
}

/// What is said of the table whose rows are in no order.
#[verifier::spinoff_prover]
proof fn lemma_chart_unordered(
    me: Lowering,
    sorted: Table,
    to: Table,
    cols: Layout,
    of: Stage,
    counts: Counts,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        of.does == Does::Counts(counts),
        told_chart(cols, of, counts),
        reached(me.whole(), cols, of, may),
        flows(
            me,
            sorted,
            groups_of(me.whole(), cols, chart_by(counts), all_asked(counts.items@), may),
        ),
        to == (Table { order: Running::Unknown, ..sorted }),
    ensures
        flows(me, to, given(me.whole(), of, false, may)),
{
    hide(reached);
    hide(given);
    hide(groups_of);
    hide(cols_of);
    let (whole, cols2) = (me.whole(), cols_of(sorted));
    let less = groups_of(whole, cols, chart_by(counts), all_asked(counts.items@), may);
    let more = given(whole, of, false, may);
    assert forall|g: Ground, f: Flow| #[trigger] less(g, f) && f.cols == cols2 implies exists|
        p: Seq<int>,
    |
        is_order(p, f.rows.len()) && more(g, #[trigger] moved(f, p)) by {
        lemma_chart_given(whole, cols, of, counts, may, g, f);
    }
    lemma_unordered(me, sorted, to, less, more);
}

/// What is said of the table of the groups, as it is sorted.
#[verifier::spinoff_prover]
proof fn lemma_chart_sorted(
    me: Lowering,
    from: Table,
    sorted: Table,
    of: Stage,
    counts: Counts,
    keys: Seq<Term>,
    terms: Seq<Source>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        of.does == Does::Counts(counts),
        of.name@ == "chart"@,
        chart_asks(cols_of(from), of, counts),
        turns_known(from.order, all_asked(counts.items@)),
        made_so(me, from, sorted, counts, keys, terms),
        flows(me, from, may),
        reached(me.whole(), cols_of(from), of, may),
    ensures
        flows(
            me,
            sorted,
            groups_of(me.whole(), cols_of(from), chart_by(counts), all_asked(counts.items@), may),
        ),
{
    hide(grouped_cols);
    hide(asks_read);
    hide(is_groups);
    hide(reads_key);
    hide(reads_texts);
    hide(clocked_cols);
    hide(known_of);
    hide(cols_of);
    hide(all_few);
    hide(groups_of);
    hide(turns_known);
    hide(reached);
    reveal(made_so);
    let (whole, cols) = (me.whole(), cols_of(from));
    let (by, asks) = (chart_by(counts), all_asked(counts.items@));
    assert(told_groups(cols, by, asks) && !has_clock(cols, by)) by {
        reveal(chart_asks);
    }
    lemma_chart_few(whole, cols, of, counts, may);
    lemma_no_clock(me, from, sorted, by, asks, keys, terms);
    lemma_groups_flow(me, from, sorted, by, asks, keys, terms, may);
}

/// What the table after says of the tables before.
#[verifier::spinoff_prover]
proof fn lemma_chart_flow(
    me: Lowering,
    from: Table,
    sorted: Table,
    to: Table,
    of: Stage,
    counts: Counts,
    keys: Seq<Term>,
    terms: Seq<Source>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        of.does == Does::Counts(counts),
        told_chart(cols_of(from), of, counts),
        turns_known(from.order, all_asked(counts.items@)),
        made_so(me, from, sorted, counts, keys, terms),
        to == (Table { order: Running::Unknown, ..sorted }),
        flows(me, from, may),
        reached(me.whole(), cols_of(from), of, may),
    ensures
        flows(me, to, given(me.whole(), of, false, may)),
{
    hide(reached);
    hide(given);
    hide(groups_of);
    hide(cols_of);
    hide(turns_known);
    lemma_chart_sorted(me, from, sorted, of, counts, keys, terms, may);
    lemma_chart_unordered(me, sorted, to, cols_of(from), of, counts, may);
}

/// What is asked of a `chart` of which something is said.
#[verifier::spinoff_prover]
proof fn lemma_chart_told(cols: Layout, order: Running, of: Stage, first: bool, counts: Counts)
    requires
        of.does == Does::Counts(counts),
        of.name@ == "chart"@,
        told_stage(cols, of),
        runs_for(order, of),
        stands(of, first),
    ensures
        chart_asks(cols, of, counts),
        turns_known(order, all_asked(counts.items@)),
        !first,
{
    hide(turns_known);
    reveal(super::beside_rows::told_besides);
    reveal(told_stats);
    reveal_strlit("chart");
    reveal_strlit("stats");
    reveal_strlit("eventstats");
    reveal_strlit("streamstats");
    assert("chart"@[0] == 'c' && "stats"@[0] == 's');
}

/// The table has the columns that the search says.
#[verifier::spinoff_prover]
proof fn lemma_chart_laid(
    me: Lowering,
    from: Table,
    sorted: Table,
    to: Table,
    of: Stage,
    counts: Counts,
    keys: Seq<Term>,
    terms: Seq<Source>,
)
    requires
        of.does == Does::Counts(counts),
        of.name@ == "chart"@,
        to == (Table { order: Running::Unknown, ..sorted }),
        made_so(me, from, sorted, counts, keys, terms),
    ensures
        laid(from, to, of),
{
    hide(asks_read);
    hide(is_groups);
    hide(reads_key);
    reveal(made_so);
    let (by, asks) = (chart_by(counts), all_asked(counts.items@));
    assert(cols_of(to) == cols_of(sorted)) by {
        reveal(cols_of);
    }
    lemma_stats_layout(cols_of(from), by, asks, cols_of(to));
    reveal_strlit("chart");
    reveal_strlit("stats");
    assert("chart"@[0] == 'c' && "stats"@[0] == 's');
}

/// What the table after says of every table before.
#[verifier::spinoff_prover]
proof fn lemma_chart_flows(
    was: Lowering,
    me: Lowering,
    from: Table,
    sorted: Table,
    to: Table,
    of: Stage,
    first: bool,
    counts: Counts,
    keys: Seq<Term>,
    terms: Seq<Source>,
)
    requires
        of.does == Does::Counts(counts),
        !first,
        goes_on(me, was),
        me.whole() == was.whole(),
        cut_free(me, was),
        chart_asks(cols_of(from), of, counts),
        of.name@ == "chart"@,
        turns_known(from.order, all_asked(counts.items@)),
        to == (Table { order: Running::Unknown, ..sorted }),
        me.elements() == Map::<Text, Text>::empty() ==> made_so(
            me,
            from,
            sorted,
            counts,
            keys,
            terms,
        ),
    ensures
        forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
            flows(was, from, may) && reached(was.whole(), cols_of(from), of, may) ==> flows(
                me,
                to,
                given(was.whole(), of, first, may),
            ),
{
    hide(reached);
    hide(given);
    hide(turns_known);
    hide(cols_of);
    let (whole, cols) = (was.whole(), cols_of(from));
    assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
        flows(was, from, may) && reached(whole, cols, of, may) implies flows(
        me,
        to,
        given(whole, of, first, may),
    ) by {
        lemma_flows_on(me, was, from, may);
        assert(me.elements() == Map::<Text, Text>::empty()) by {
            reveal(flows);
        }
        lemma_chart_flow(me, from, sorted, to, of, counts, keys, terms, may);
    }
}

/// A table of groups in no order is what the stage promises.
#[verifier::spinoff_prover]
proof fn lemma_chart(
    was: Lowering,
    me: Lowering,
    from: Table,
    sorted: Table,
    to: Table,
    of: Stage,
    first: bool,
    counts: Counts,
    keys: Seq<Term>,
    terms: Seq<Source>,
)
    requires
        of.does == Does::Counts(counts),
        of.name@ == "chart"@,
        me.stays_but_aside(was),
        to == (Table { order: Running::Unknown, ..sorted }),
        chart_asks(cols_of(from), of, counts) && me.elements() == Map::<Text, Text>::empty()
            && cut_free(me, was) ==> made_so(me, from, sorted, counts, keys, terms),
    ensures
        stage_said(was, from, me, to, of, first),
{
    hide(reached);
    hide(given);
    hide(told_stage);
    hide(runs_for);
    hide(laid);
    hide(turns_known);
    hide(cols_of);
    lemma_aside_goes_on(me, was);
    lemma_goes_on_same(me, was);
    let (whole, cols) = (me.whole(), cols_of(from));
    if told_stage(cols, of) && runs_for(from.order, of) && stands(of, first) && cut_free(me, was) {
        lemma_chart_told(cols, from.order, of, first, counts);
        if me.elements() == Map::<Text, Text>::empty() {
            lemma_chart_laid(me, from, sorted, to, of, counts, keys, terms);
        }
        lemma_chart_flows(was, me, from, sorted, to, of, first, counts, keys, terms);
    }
}

/// A table that has no order is said of by what is allowed of its rows in other places.
#[verifier::spinoff_prover]
proof fn lemma_unordered(
    me: Lowering,
    table: Table,
    to: Table,
    may: spec_fn(Ground, Flow) -> bool,
    more: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, table, may),
        to == (Table { order: Running::Unknown, ..table }),
        forall|g: Ground, f: Flow| #[trigger]
            may(g, f) && f.cols == cols_of(table) ==> exists|p: Seq<int>|
                is_order(p, f.rows.len()) && more(g, #[trigger] moved(f, p)),
    ensures
        flows(me, to, more),
{
    reveal(flows);
    let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(names(me), table.order, values) && table_of(
            table.plan.formal(),
            names(me),
            as_told(me.whole(), cols_of(table), table.order, values, may),
        );
    let (of, cols) = (me.whole(), cols_of(table));
    assert(cols_of(to) == cols) by {
        reveal(cols_of);
    }
    let (a, b) = (
        as_told(of, cols, table.order, values, may),
        as_told(of, cols, to.order, values, more),
    );
    assert forall|g: Ground, rows: Tuples| #[trigger] a(g, rows) implies b(g, rows) by {
        assert(flowing(g, of, cols, table.order, values, may, rows));
        let found = lemma_a_flow(g, of, cols, table.order, values, may, rows);
        let f = flow_in(cols, rows, found);
        assert(may(g, f));
        let p = choose|p: Seq<int>| is_order(p, f.rows.len()) && more(g, #[trigger] moved(f, p));
        let other = p.map_values(|i: int| found[i]);
        assert(is_order(other, rows.len())) by {
            assert forall|i: int, j: int| 0 <= i < j < rows.len() implies #[trigger] other[i]
                != #[trigger] other[j] by {
                assert(p[i] != p[j]);
                if p[i] < p[j] {
                    assert(found[p[i]] != found[p[j]]);
                } else {
                    assert(found[p[j]] != found[p[i]]);
                }
            }
        }
        assert(flow_in(cols, rows, other).rows =~= moved(f, p).rows);
        assert(may_run(g, to.order, values, rows, other));
    }
    assert(order_known(names(me), to.order, values));
    lemma_table_less(table.plan.formal(), names(me), a, b);
}

/// A stop goes through it.
#[verifier::spinoff_prover]
proof fn lemma_chart_carried(
    was: Lowering,
    me: Lowering,
    from: Table,
    sorted: Table,
    to: Table,
    counts: Counts,
    keys: Seq<Term>,
    terms: Seq<Source>,
)
    requires
        me.stays_but_aside(was),
        has_no_element(was),
        cut_free(me, was),
        to == (Table { order: Running::Unknown, ..sorted }),
        me.elements() == Map::<Text, Text>::empty() ==> made_so(
            me,
            from,
            sorted,
            counts,
            keys,
            terms,
        ),
    ensures
        carries(was, from, me, to),
{
    hide(asks_read);
    hide(reads_key);
    hide(clocked_cols);
    hide(cols_of);
    reveal(made_so);
    lemma_aside_goes_on(me, was);
    lemma_goes_on_same(me, was);
    assert(me.elements() == Map::<Text, Text>::empty());
    super::counted::lemma_groups_rest(
        me,
        from,
        sorted,
        chart_by(counts),
        all_asked(counts.items@),
        keys,
        terms,
    );
    super::stopped::lemma_carries_rests(was, from, me, to);
}

} // verus!

/// `chart` of what is proved; any other table as it was.
#[verus_spec(r =>
    ensures
        match r {
            Ok(to) => {
                &&& of.does == Does::Counts(*counts) ==> forall|first: bool| #[trigger] stage_said(*old(me), table, *final(me), to, *of, first)
                &&& of.name@ == "chart"@
                &&& told_chart(cols_of(table), *of, *counts) && has_no_element(*old(me)) && cut_free(*final(me), *old(me))
                    ==> carries(*old(me), table, *final(me), to)
            },
            Err(from) => from == table && !told_chart(cols_of(table), *of, *counts) && *final(me) == *old(me),
        },
)]
pub(super) fn charted(
    me: &mut Lowering,
    of: &Stage,
    counts: &Counts,
    table: Table,
) -> Result<Table, Table> {
    proof! { reveal(chart_asks); }
    let Some(by) = &counts.by else {
        return Err(table);
    };
    if of.name.as_str() != "chart" || !of.options.is_empty() || counts.has_where {
        return Err(table);
    }
    let names: Vec<String> = if counts.over.is_empty() {
        if by.len() > 1 {
            return Err(table);
        }
        by.clone()
    } else {
        match &counts.over[0] {
            Some(one) if counts.over.len() == 1 && by.is_empty() => vec![one.clone()],
            _ => return Err(table),
        }
    };
    proof! {
        assert(texts_of(names@) =~= chart_by(*counts));
    }
    let Some(asks) = read_all(&counts.items) else {
        return Err(table);
    };
    if !are_keys(names.as_slice(), &table, false)
        || !are_asks(&asks, names.as_slice(), &table, false)
    {
        return Err(table);
    }
    proof_decl! { let ghost (was, from) = (*me, table); }
    let tests = tests(me, &asks, &table);
    let sorted = grouped(me, names.as_slice(), &asks, &tests, table);
    proof_decl! { let ghost held = sorted; }
    let to = Table {
        order: Running::Unknown,
        ..sorted
    };
    proof! {
        reveal(made_so);
        if chart_asks(cols_of(from), *of, *counts) && me.elements() == Map::<Text, Text>::empty() && cut_free(*me, was) {
            let (keys, terms) = choose|keys: Seq<Term>, terms: Seq<Source>| #[trigger] clocked_as(*me, from, held, chart_by(*counts), all_asked(counts.items@), keys, terms);
            assert(made_so(*me, from, held, *counts, keys, terms));
        }
        let (keys, terms) = choose|keys: Seq<Term>, terms: Seq<Source>| chart_asks(cols_of(from), *of, *counts) && me.elements() == Map::<Text, Text>::empty()
                && cut_free(*me, was) ==> #[trigger] made_so(*me, from, held, *counts, keys, terms);
        if of.does == Does::Counts(*counts) {
            assert forall|first: bool| #[trigger] stage_said(was, from, *me, to, *of, first) by {
                lemma_chart(was, *me, from, held, to, *of, first, *counts, keys, terms);
            }
        }
        if told_chart(cols_of(from), *of, *counts) && has_no_element(was) && cut_free(*me, was) {
            lemma_chart_carried(was, *me, from, held, to, *counts, keys, terms);
        }
    }
    Ok(to)
}

verus! {

// ---- Whether a later stage goes by the order of the rows
/// Whether a function is one that is known not to go by the order of the rows.
pub(in crate::spl) open spec fn orderless(word: Text) -> bool {
    ||| word == "count"@
    ||| word == "c"@
    ||| word == "dc"@
    ||| word == "distinct_count"@
    ||| word == "values"@
    ||| word == "sum"@
    ||| word == "avg"@
    ||| word == "mean"@
    ||| word == "min"@
    ||| word == "max"@
    ||| word == "stdev"@
    ||| word == "stdevp"@
    ||| word == "var"@
    ||| word == "varp"@
    ||| word == "earliest"@
    ||| word == "latest"@
}

/// Whether every aggregate that is asked for is such a one.
pub(in crate::spl) open spec fn all_orderless(items: Seq<Item>) -> bool {
    forall|k: int|
        0 <= k < items.len() ==> ((#[trigger] items[k]).asks matches Some(a) && orderless(
            a.function@,
        ))
}

/// Whether a stage may go by the order of the rows before it: a `sort` gives its own, and what is
/// not known to go by none may.
pub(in crate::spl) open spec fn reads_order(of: Stage) -> bool {
    match of.does {
        Does::Search(_) | Does::Where(_) | Does::Eval(_) | Does::Columns(_) => false,
        Does::Rename(_) | Does::Regex(_) | Does::Rex(_) | Does::Fill(_) => false,
        Does::Sort(_) | Does::Top(_) | Does::Bin(_) | Does::Convert(_) => false,
        Does::Makemv(_) | Does::Nomv(_) | Does::Lookup(_) => false,
        Does::Unread => !shown_only(of.name@),
        Does::Dedup(dedup) => dedup.keys@.len() == 0,
        Does::Counts(counts) => of.name@ == "streamstats"@ || !all_orderless(counts.items@),
        _ => true,
    }
}

/// Whether the rows after a stage are in an order that does not go by the one before.
pub(in crate::spl) open spec fn gives_order(of: Stage) -> bool {
    ||| of.does is Sort
    ||| of.does is Top
    ||| of.does is Counts && (of.name@ == "stats"@ || of.name@ == "chart"@)
}

/// Whether a stage after the one at a place goes by the order of its rows.
pub(in crate::spl) open spec fn order_read(of: Pipeline, i: int) -> bool {
    exists|j: int|
        i < j < of.stages@.len() && reads_order(#[trigger] of.stages@[j]) && forall|k: int|
            i < k < j ==> !gives_order(#[trigger] of.stages@[k])
}

} // verus!

#[verus_spec(r => ensures r == orderless(word@))]
fn is_orderless(word: &str) -> bool {
    word == "count"
        || word == "c"
        || word == "dc"
        || word == "distinct_count"
        || word == "values"
        || word == "sum"
        || word == "avg"
        || word == "mean"
        || word == "min"
        || word == "max"
        || word == "stdev"
        || word == "stdevp"
        || word == "var"
        || word == "varp"
        || word == "earliest"
        || word == "latest"
}

#[verus_spec(r => ensures r == all_orderless(items@))]
fn are_orderless(items: &[Item]) -> bool {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= items@.len(),
            forall|m: int| 0 <= m < k ==> ((#[trigger] items@[m]).asks matches Some(a) && orderless(a.function@)),
        decreases items@.len() - k,
    ))]
    while k < items.len() {
        let some = match &items[k].asks {
            Some(asks) => is_orderless(asks.function.as_str()),
            None => false,
        };
        if !some {
            return false;
        }
        k += 1;
    }
    true
}

#[verus_spec(r => ensures r == shown_only(name@))]
fn is_shown(name: &str) -> bool {
    name == "fieldformat"
        || name == "highlight"
        || name == "hilite"
        || name == "iconify"
        || name == "localop"
        || name == "noop"
        || name == "redistribute"
        || name == "require"
        || name == "rtorder"
}

#[verus_spec(r => ensures r == reads_order(*of))]
fn reads(of: &Stage) -> bool {
    match &of.does {
        Does::Search(_) | Does::Where(_) | Does::Eval(_) | Does::Columns(_) => false,
        Does::Rename(_) | Does::Regex(_) | Does::Rex(_) | Does::Fill(_) => false,
        Does::Sort(_) | Does::Top(_) | Does::Bin(_) | Does::Convert(_) => false,
        Does::Makemv(_) | Does::Nomv(_) | Does::Lookup(_) => false,
        Does::Unread => !is_shown(of.name.as_str()),
        Does::Dedup(dedup) => dedup.keys.is_empty(),
        Does::Counts(counts) => {
            of.name.as_str() == "streamstats" || !are_orderless(counts.items.as_slice())
        }
        _ => true,
    }
}

#[verus_spec(r => ensures r == gives_order(*of))]
fn gives(of: &Stage) -> bool {
    match &of.does {
        Does::Sort(_) | Does::Top(_) => true,
        Does::Counts(_) => of.name.as_str() == "stats" || of.name.as_str() == "chart",
        _ => false,
    }
}

/// Whether a stage after the one at a place goes by the order of its rows.
#[verus_spec(r =>
    requires
        i < of.stages@.len(),
    ensures
        r == order_read(*of, i as int),
)]
pub(super) fn is_order_read(of: &Pipeline, i: usize) -> bool {
    if i >= of.stages.len() {
        return false;
    }
    let mut j = i + 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i < j <= of.stages@.len(),
            forall|k: int| i < k < j ==> !reads_order(#[trigger] of.stages@[k]) && !gives_order(of.stages@[k]),
        decreases of.stages@.len() - j,
    ))]
    while j < of.stages.len() {
        if reads(&of.stages[j]) {
            return true;
        }
        if gives(&of.stages[j]) {
            proof! {
                assert forall|m: int| i < m < of.stages@.len() && reads_order(#[trigger] of.stages@[m])
                    implies exists|k: int| i < k < m && gives_order(#[trigger] of.stages@[k]) by {
                    assert(gives_order(of.stages@[j as int]));
                }
            }
            return false;
        }
        j += 1;
    }
    false
}
