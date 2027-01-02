//! An `mv-apply` of one row, run over a table of that row alone (#5243): what the expansion of
//! that table and the stages after it may give is what the pipeline may give of the rows that
//! the row expands to, where the one row has only the columns that the query writes.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop, each_row};
use opentide_semantics::value::{Record, Text};
use vstd::iset::ISet;
use vstd::prelude::*;

use super::super::applied_rows::lemma_applied_stages;
use super::super::meaning::tables::expanded::{
    applied_stages, expand_at, expand_of, expand_rows, expanded, expanded_columns, expands,
    stages_of, sub_table, well_listed,
};
use super::super::meaning::tables::rows::{Rows, exactly, picks, row_by_row, then};
use super::super::meaning::{Asked, Tabled};
use super::super::staged::{after_stage, after_stages};
use super::super::tree::{Does, Expand, Stage};
use super::super::unnamed::rows_alike;
use super::super::unnamed_stages::{grown_after, paired, plain_stage, shapes_alike};
use super::listed::{
    lemma_columns_pair, lemma_expands_pair, lemma_plain_lists, listed_names, plain_lists,
};
use super::parted::{comes_of, lemma_comes_of, lemma_shapes_after, lemma_stays_stopped, with_may};

verus! {

/// The stages that are shown over a table, whose names are alike under `n`.
pub(in crate::kql) open spec fn plain_pipeline(
    q: Asked,
    t: Tabled,
    of: Seq<Stage>,
    n: ISet<Text>,
) -> bool {
    &&& forall|i: int|
        0 <= i < of.len() ==> plain_stage(
            q,
            after_stages(q, t, of, i as nat),
            #[trigger] of[i],
            grown_after(q, t, of, n, i as nat),
        )
    &&& forall|i: int| 0 <= i < of.len() ==> !((#[trigger] of[i]).is is Sort)
}

/// The expansion of a table of one row gives what the row expands to.
proof fn lemma_of_one(q: Asked, one: Tabled, ex: Stage, row: Record, f: Fate<Seq<Record>>)
    requires
        then(exactly(Ok(seq![row])), expand_rows(q, one, ex))(f),
        !expands(q, one, ex, row, Err(Stop::Row)),
    ensures
        expands(q, one, ex, row, f),
{
    let rows = seq![row];
    let g = choose|g: Fate<Seq<Record>>| #[trigger]
        exactly(Ok(rows))(g) && match g {
            Err(stop) => f == Err::<Seq<Record>, Stop>(stop),
            Ok(rows) => expand_rows(q, one, ex)(rows)(f),
        };
    assert(row_by_row(1, expand_at(q, one, ex, rows))(f));
    let pick = choose|pick: spec_fn(int) -> Fate<Seq<Record>>| #[trigger]
        picks(1, expand_at(q, one, ex, rows), pick, f);
    assert(expand_at(q, one, ex, rows)(0, pick(0)));
    assert(rows[0] == row);
    reveal_with_fuel(each_row, 2);
    if let Ok(more) = pick(0) {
        assert(Seq::<Record>::empty() + more =~= more);
    }
}

/// Each outcome over the table of the one row is one of the pipeline over what the whole row
/// expands to, in the columns that both have.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_one_row(
    q: Asked,
    t: Tabled,
    one: Tabled,
    s: Stage,
    ex: Stage,
    n: ISet<Text>,
    row: Record,
    part: Record,
    e: Fate<Seq<Record>>,
) -> (r: (Fate<Seq<Record>>, Fate<Seq<Record>>))
    requires
        ({
            &&& s.is matches Does::Apply(x, of, _)
            &&& ex.is == Does::Expand(x)
            &&& well_listed(one, x)
            &&& plain_lists(one, x, n)
            &&& plain_pipeline(q, expanded(q, one, ex), of@, listed_names(x, n))
            &&& (after_stages(q, expanded(q, one, ex), of@, of@.len()).may)(e)
        }),
        shapes_alike(one, t, n),
        one.may == exactly(Ok(seq![part])),
        rows_alike(part, row, t.stored, n),
        !expands(q, t, s, row, Err(Stop::Row)),
    ensures
        expands(q, t, s, row, r.0),
        s.is matches Does::Apply(x, of, _) && match r.0 {
            Err(stop) => e == Err::<Seq<Record>, Stop>(stop),
            Ok(rows) => {
                let made = applied_stages(q, sub_table(t, x, rows), s, stages_of(s));
                let was = after_stages(q, expanded(q, one, ex), of@, of@.len());
                let names = grown_after(
                    q,
                    expanded(q, one, ex),
                    of@,
                    listed_names(x, n),
                    of@.len(),
                );
                &&& (made.may)(r.1)
                &&& paired(was.stored, names, e, r.1)
                &&& shapes_alike(was, made, names)
            },
        },
{
    if let Does::Apply(x, of, _) = s.is {
        let a = expanded(q, one, ex);
        let m = listed_names(x, n);
        let len = of@.len();
        lemma_plain_lists(one, t, x, n);
        lemma_plain_lists(t, one, x, n);
        assert(a.may == then(one.may, expand_rows(q, one, ex)));
        assert(a.columns == expanded_columns(one, x, x.lists@.len()));
        let h = lemma_comes_of(q, a, of@, len, m, e);
        if expands(q, one, ex, part, Err(Stop::Row)) {
            let g = lemma_expands_pair(q, one, t, ex, s, x, n, part, row, Err(Stop::Row));
            assert(false);
        }
        lemma_of_one(q, one, ex, part, h);
        let g = lemma_expands_pair(q, one, t, ex, s, x, n, part, row, h);
        match g {
            Err(stop) => {
                lemma_stays_stopped(q, a, of@, len, m, stop, e);
                (g, e)
            },
            Ok(rows) => {
                let b = sub_table(t, x, rows);
                lemma_columns_pair(one, t, x, n);
                assert(shapes_alike(a, b, m));
                assert((b.may)(g));
                lemma_applied_stages(q, b, s, len);
                let o = choose|o: Fate<Seq<Record>>| #[trigger]
                    (after_stages(q, b, of@, len).may)(o) && paired(
                        after_stages(q, a, of@, len).stored,
                        grown_after(q, a, of@, m, len),
                        e,
                        o,
                    );
                lemma_shapes_after(q, a, b, of@, len, m);
                (g, o)
            },
        }
    } else {
        (e, e)
    }
}

} // verus!
