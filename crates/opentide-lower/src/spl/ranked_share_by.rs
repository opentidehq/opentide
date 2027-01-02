//! What `top` and `rare` say of the share of each value beside a `by`.
//!
//! What is proved: of the rows that have every field of `by` and of the command, each with how
//! many such rows its `by` has, the groups with their count and that number, cut to the limit of
//! each `by`, are the meaning's `ranking` ([`lemma_shares_by`]). [`super::ranked_share`] makes
//! such a table where no field of `by` may hold a list.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::text::fits;
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

use super::firsts::first_each;
use super::meaning::stages::rows::at;
use super::meaning::stages::statistics::{
    Ranked, cells_of, grouped, has_keys, is_number, members, only_has, ranked_names, ranking,
    ranks, rows_with, share_of, times_in, values_of,
};
use super::meaning::stages::{Flow, Searched};
use super::meaning::{column_of, known_of, place_of};
use super::ranked_each::{
    by_of, by_values, kept_of, lemma_by_key, lemma_each_ranks, lemma_kept_of, lemma_rows_kept,
    unlimited,
};
use super::ranked_said::{is_counted, keys_of as text_keys, lemma_ranked_rows, picks, plainly};
use super::ranked_share_said::{
    all_valued, are_shared, have_rows, is_group_of, is_share_row, lemma_all_valued, lemma_as_many,
    lemma_counts, lemma_grouped_rows, lemma_kept_same, lemma_layout, lemma_shared_row, part_asks,
    reads_bare, shares_cols,
};

verus! {

/// What is asked with the fields of `by` as fields: its groups are those of `of`.
pub(in crate::spl) open spec fn flat(of: Ranked) -> Ranked {
    Ranked { by: Seq::empty(), fields: of.by + of.fields, ..of }
}

/// What a row's `by` is read as.
pub(in crate::spl) open spec fn by_cells(
    s: Searched,
    cols: super::meaning::Layout,
    of: Ranked,
) -> spec_fn(Record) -> Seq<Value> {
    |row: Record| cells_of(s, cols, of.by + of.fields)(row).take(of.by.len() as int)
}

/// What a share is of is how many rows of its `by` have every field.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_total_by(
    s: Searched,
    before: Flow,
    of: Ranked,
    beside: Flow,
    g: Seq<Text>,
)
    requires
        g.len() == of.by.len(),
        have_rows(s, before, flat(of), beside),
        forall|i: int|
            0 <= i < before.rows.len() ==> reads_bare(
                s,
                before.cols,
                of.by + of.fields,
                #[trigger] before.rows[i],
            ),
    ensures
        rows_with(before.rows, cells_of(s, before.cols, of.by + of.fields), g) == members(
            beside.rows,
            by_cells(s, beside.cols, of),
            g,
            false,
        ).len(),
{
    hide(reads_bare);
    hide(members);
    hide(super::looked_said::are_there);
    hide(cells_of);
    let all = of.by + of.fields;
    let a = cells_of(s, before.cols, all);
    let b = cells_of(s, beside.cols, all);
    let keep = |row: Record| super::looked_said::are_there(before.cols, row, all);
    let valued = |row: Record|
        forall|i: int| 0 <= i < a(row).len() ==> values_of(#[trigger] a(row)[i]).len() > 0;
    assert forall|i: int| 0 <= i < before.rows.len() implies valued(#[trigger] before.rows[i])
        == keep(before.rows[i]) by {
        lemma_all_valued(s, before.cols, all, before.rows[i]);
        assert(valued(before.rows[i]) == all_valued(a(before.rows[i])));
    }
    lemma_kept_same(before.rows, valued, keep);
    let there = before.rows.filter(keep);
    let front = |row: Record| a(row).take(g.len() as int);
    assert(flat(of).fields == all);
    assert forall|i: int| 0 <= i < there.len() implies front(#[trigger] there[i]) == by_cells(
        s,
        beside.cols,
        of,
    )(beside.rows[i]) by {
        assert(a(there[i]) == b(beside.rows[i]));
    }
    lemma_as_many(there, front, beside.rows, by_cells(s, beside.cols, of), g);
}

/// The groups with their shares, the first of each `by`, are what `top` or `rare` gives.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_shares_by(
    s: Searched,
    before: Flow,
    of: Ranked,
    rare: bool,
    beside: Flow,
    mid: Flow,
    found: Seq<int>,
    run: Seq<Record>,
    cut: Seq<Record>,
    after: Flow,
)
    requires
        of.by.len() > 0,
        of.fields.len() > 0,
        of.has_count && of.has_percent && of.count != of.percent,
        !(of.by + of.fields).contains(of.percent),
        shares_cols(before.cols, beside.cols, mid.cols, flat(of)),
        have_rows(s, before, flat(of), beside),
        forall|i: int|
            0 <= i < before.rows.len() ==> reads_bare(
                s,
                before.cols,
                of.by + of.fields,
                #[trigger] before.rows[i],
            ),
        forall|k: Seq<Text>|
            k.len() == (of.by + of.fields).len() ==> fits(
                (#[trigger] members(
                    before.rows,
                    cells_of(s, before.cols, of.by + of.fields),
                    k,
                    false,
                ).len() * 100) as int,
            ),
        grouped(
            s,
            beside.cols,
            beside.rows,
            cells_of(s, beside.cols, of.by + of.fields),
            of.by + of.fields,
            part_asks(of),
            plainly(),
            mid,
        ),
        forall|i: int| 0 <= i < mid.rows.len() ==> is_counted(mid.cols, of, #[trigger] mid.rows[i]),
        // The number of a group is how many rows its `by` has.
        forall|i: int, k: Seq<Text>|
            0 <= i < mid.rows.len() && k.len() == (of.by + of.fields).len() && #[trigger] has_keys(
                mid.cols,
                of.by + of.fields,
                k,
                #[trigger] mid.rows[i],
            ) ==> at(mid.rows[i], column_of(of.percent)) == Value::Int(
                members(
                    beside.rows,
                    by_cells(s, beside.cols, of),
                    k.take(of.by.len() as int),
                    false,
                ).len() as int,
            ),
        picks(mid.cols, unlimited(of), rare, mid.rows, found, run),
        cut == if of.most > 0 {
            first_each(run, |row: Record| by_values(mid.cols, of, row), of.most)
        } else {
            run
        },
        after.cols == mid.cols,
        are_shared(of, cut, after.rows),
    ensures
        ranking(s, before, of, rare, after),
{
    hide(members);
    hide(picks);
    hide(ranks);
    hide(share_of);
    hide(rows_with);
    hide(reads_bare);
    hide(have_rows);
    hide(super::meaning::stages::statistics::groups_layout);
    hide(super::meaning::stages::statistics::honest);
    hide(is_counted);
    hide(has_keys);
    hide(only_has);
    hide(is_group_of);
    hide(is_share_row);
    hide(grouped);
    hide(cells_of);
    hide(known_of);
    hide(first_each);
    hide(by_values);
    hide(super::firsts::whole_key);
    hide(place_of);
    hide(at);
    let by = of.by + of.fields;
    let n = of.by.len() as int;
    let f = flat(of);
    let cols = mid.cols;
    assert(f.by + f.fields =~= by);
    let a = cells_of(s, before.cols, by);
    assert(part_asks(f) == part_asks(of));
    assert(forall|row: Record| (#[trigger] cells_of(s, beside.cols, by)(row)).len() == by.len())
        by {
        reveal(cells_of);
    }
    assert forall|i: int| 0 <= i < mid.rows.len() implies is_counted(
        cols,
        f,
        #[trigger] mid.rows[i],
    ) && is_counted(cols, unlimited(of), mid.rows[i]) by {
        assert(is_counted(cols, of, mid.rows[i]));
        reveal(is_counted);
    }
    let had = lemma_grouped_rows(s, before, f, beside, mid);
    assert(place_of(cols, of.count) == column_of(of.count));
    assert forall|i: int| 0 <= i < mid.rows.len() implies has_keys(
        cols,
        by,
        had[i],
        #[trigger] mid.rows[i],
    ) && is_number(
        at(mid.rows[i], place_of(cols, of.count)),
        (members(before.rows, a, had[i], false).len() as int, 1),
    ) by {
        assert(is_group_of(s, before, f, cols, had[i], mid.rows[i]));
        reveal(is_group_of);
        let c = members(before.rows, a, had[i], false).len() as int;
        assert(c * 1 == c);
    }
    let all = lemma_ranked_rows(
        before.rows,
        a,
        cols,
        unlimited(of),
        rare,
        had,
        mid.rows,
        found,
        run,
    );
    // Which of them stay.
    let gs = by_of(all, n);
    let values = |row: Record| by_values(cols, of, row);
    let kept = if of.most > 0 {
        kept_of(gs, of.most, run.len() as int)
    } else {
        Seq::new(run.len(), |i: int| i)
    };
    let ks = kept.map_values(|i: int| all[i]);
    assert(cut.len() == kept.len() && ranks(before.rows, a, of, rare, ks) && forall|i: int|
        0 <= i < kept.len() ==> 0 <= #[trigger] kept[i] < run.len() && cut[i] == run[kept[i]]) by {
        if of.most > 0 {
            assert forall|i: int| 0 <= i < run.len() implies super::firsts::whole_key(
                values(#[trigger] run[i]),
            ) == Some(text_keys(gs[i])) by {
                assert(all[i] == had[found[i]]);
                assert(had.contains(all[i]));
                assert(all[i].len() == by.len()) by {
                    assert(is_group_of(s, before, f, cols, had[found[i]], mid.rows[found[i]]));
                    reveal(is_group_of);
                }
                assert(has_keys(cols, by, all[i], run[i]));
                lemma_by_key(cols, of, run[i], all[i]);
            }
            lemma_rows_kept(run, values, gs, of.most);
            lemma_kept_of(gs, of.most, run.len() as int);
            lemma_each_ranks(before.rows, a, of, rare, all);
        } else {
            assert(unlimited(of) == of);
            assert(ks =~= all);
        }
    }
    let some = Seq::new(kept.len(), |i: int| found[kept[i]]);
    assert(after.rows.len() == cut.len()) by {
        reveal(are_shared);
    }
    assert forall|i: int| 0 <= i < ks.len() implies {
        let (k, row) = (#[trigger] ks[i], after.rows[i]);
        let count = members(before.rows, a, k, false).len();
        &&& only_has(cols, row, by + ranked_names(of))
        &&& has_keys(cols, by, k, row)
        &&& is_number(at(row, place_of(cols, of.count)), (count as int, 1))
        &&& is_number(
            at(row, place_of(cols, of.percent)),
            share_of(count, rows_with(before.rows, a, k.take(n))),
        )
        &&& at(row, column_of(of.percent)) is Real
        &&& mid.rows.contains(cut[i])
    } by {
        let x = kept[i];
        let (k, row, was, j) = (ks[i], after.rows[i], cut[i], found[x]);
        assert(k == all[x] && was == run[x]);
        assert(was == mid.rows[j] && k == had[j]);
        assert(is_group_of(s, before, f, cols, k, was));
        assert(k.len() == by.len() && members(before.rows, a, k, false).len() > 0) by {
            reveal(is_group_of);
        }
        let total = rows_with(before.rows, a, k.take(n));
        lemma_total_by(s, before, of, beside, k.take(n));
        assert(has_keys(cols, by, had[j], mid.rows[j]));
        assert(at(was, column_of(of.percent)) == Value::Int(total as int));
        assert(total > 0) by {
            lemma_counts(s, before, f, beside, k);
            lemma_within(
                beside.rows,
                cells_of(s, beside.cols, by),
                by_cells(s, beside.cols, of),
                k,
                n,
            );
        }
        assert(is_share_row(of, was, row)) by {
            reveal(are_shared);
        }
        assert(is_share_row(f, was, row)) by {
            reveal(is_share_row);
        }
        assert(ranked_names(of) =~= seq![of.count, of.percent]);
        lemma_shared_row(s, before, f, cols, k, total, was, row);
    }
    assert forall|i: int| 0 <= i < after.rows.len() implies at(
        #[trigger] after.rows[i],
        column_of(of.percent),
    ) is Real by {
        assert(ks[i] == ks[i]);
    }
    assert forall|i: int| 0 <= i < cut.len() implies mid.rows.contains(#[trigger] cut[i]) by {
        assert(ks[i] == ks[i]);
    }
    assert(are_shared(f, cut, after.rows)) by {
        reveal(is_share_row);
    }
    lemma_layout(s, before, f, beside, mid, cut, after);
    assert(ranked_names(f) == ranked_names(of));
    assert(ranking(s, before, of, rare, after));
}

/// A row that has a key has each front of it.
pub(in crate::spl) proof fn lemma_front(cells: Seq<Value>, k: Seq<Text>, n: int)
    requires
        cells.len() == k.len(),
        0 <= n <= k.len(),
        times_in(cells, k, false) > 0,
    ensures
        times_in(cells.take(n), k.take(n), false) > 0,
    decreases k.len(),
{
    if n == k.len() {
        assert(cells.take(n) =~= cells && k.take(n) =~= k);
    } else {
        let (c, j) = (cells.drop_last(), k.drop_last());
        let t = times_in(c, j, false);
        let m = values_of(cells.last()).filter(
            |x: Value| super::meaning::terms::text_of(x) == Some(k.last()),
        ).len();
        assert(times_in(cells, k, false) == t * m);
        assert(t > 0) by (nonlinear_arith)
            requires
                t * m > 0,
        ;
        lemma_front(c, j, n);
        assert(c.take(n) =~= cells.take(n) && j.take(n) =~= k.take(n));
    }
}

/// A key has no more rows than its `by`.
proof fn lemma_within(
    rows: Seq<Record>,
    cells: spec_fn(Record) -> Seq<Value>,
    front: spec_fn(Record) -> Seq<Value>,
    k: Seq<Text>,
    n: int,
)
    requires
        0 <= n <= k.len(),
        forall|row: Record| #[trigger] front(row) == cells(row).take(n),
        forall|row: Record| (#[trigger] cells(row)).len() == k.len(),
        members(rows, cells, k, false).len() > 0,
    ensures
        members(rows, front, k.take(n), false).len() > 0,
    decreases rows.len(),
{
    let last = rows.last();
    assert(front(last) == cells(last).take(n));
    assert(cells(last).len() == k.len());
    if times_in(cells(last), k, false) > 0 {
        lemma_front(cells(last), k, n);
    } else {
        lemma_within(rows.drop_last(), cells, front, k, n);
    }
}

} // verus!
