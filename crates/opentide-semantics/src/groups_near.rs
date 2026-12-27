//! `hop`, `group` and `window` over two tables that are the same in the
//! columns they ask for.

use vstd::prelude::*;

use crate::aggregate::AggregateOf;
#[cfg(verus_keep_ghost)]
use crate::aggregate::aggregate;
#[cfg(verus_keep_ghost)]
use crate::backed::{in_a_group, lemma_parts, lemma_some_of};
use crate::demand::Columns;
#[cfg(verus_keep_ghost)]
use crate::demand::*;
#[cfg(verus_keep_ghost)]
use crate::each::{
    all, all_both, all_shuffled, all_take, below, hold_below, lemma_grouped, lemma_one,
    lemma_ordered, stand_below,
};
use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::heeds::*;
#[cfg(verus_keep_ghost)]
use crate::kept_columns::*;
#[cfg(verus_keep_ghost)]
use crate::keys::*;
use crate::keys::{By, Group, Groups, KeyedBy, Placed, Reads, Says};
#[cfg(verus_keep_ghost)]
use crate::lineage::{each_same, fates_near, tables_near};
use crate::nodes::FrameOf;
#[cfg(verus_keep_ghost)]
use crate::nodes::{self, aggregates, framed, group, holds_on, hop, some_of, window, windowed};
#[cfg(verus_keep_ghost)]
use crate::nodes_near::*;
#[cfg(verus_keep_ghost)]
use crate::reading::each_row_same;
use crate::value::*;
use crate::words::*;

verus! {

/// Whether each of some aggregates reads these columns alone.
pub open spec fn aggs_heed(of: Seq<AggregateOf>, columns: Columns) -> bool {
    forall|i: int| 0 <= i < of.len() ==> aggregate_heeds(#[trigger] of[i], columns)
}

/// The names of some aggregates.
pub open spec fn agg_names(of: Seq<AggregateOf>) -> ISet<Text> {
    ISet::new(|c: Text| exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]).agg.name == c)
}

/// The same events are behind tables that are near.
pub proof fn behind_near(a: Table, b: Table, columns: Columns)
    requires
        tables_near(a, b, columns),
    ensures
        behind(a) == behind(b),
    decreases a.len(),
{
    hide(near);
    if a.len() > 0 {
        let (s, t) = (a.drop_last(), b.drop_last());
        assert forall|i: int| 0 <= i < s.len() implies near(
            (#[trigger] s[i]).row,
            t[i].row,
            columns,
        ) && s[i].behind == t[i].behind by {
            assert(s[i] == a[i]);
        }
        behind_near(s, t, columns);
        assert(a[a.len() - 1].behind == b[a.len() - 1].behind);
    }
}

/// The aggregates of some rows.
pub proof fn aggregates_near(
    e: Env,
    aggs: Seq<AggregateOf>,
    own: Columns,
    a: Table,
    b: Table,
    rows: Seq<int>,
    turn: Site,
    at: Scope,
)
    requires
        aggs_heed(aggs, own),
        tables_near(a, b, own),
        all(rows, below(a.len())),
    ensures
        aggregates(e, aggs, a, rows, turn, at) == aggregates(e, aggs, b, rows, turn, at),
{
    hide(tables_near);
    hide(aggregate);
    hide(aggregate_heeds);
    let f = |i: int| aggregate(e, aggs[i], a, rows, turn, at);
    let g = |i: int| aggregate(e, aggs[i], b, rows, turn, at);
    assert forall|i: int| 0 <= i < aggs.len() implies #[trigger] f(i) == g(i) by {
        aggregate_near(e, aggs[i], own, a, b, rows, turn, at);
    }
    each_same(aggs.len(), f, g);
}

/// `group`. All it gives is what its own terms make.
#[verifier::spinoff_prover]
pub proof fn group_rows(
    e: Env,
    a: Table,
    b: Table,
    names: Seq<Text>,
    by: KeyedBy,
    aggs: Seq<AggregateOf>,
    max_groups: Option<nat>,
    past: Option<PastGroups>,
    on_empty: Option<OnEmpty>,
    own: Columns,
    at: Scope,
)
    requires
        all_heed(by.terms, own),
        aggs_heed(aggs, own),
        tables_near(a, b, own),
    ensures
        group(e, a, names, by, aggs, max_groups, past, on_empty, at) == group(
            e,
            b,
            names,
            by,
            aggs,
            max_groups,
            past,
            on_empty,
            at,
        ),
{
    hide(tables_near);
    hide(near);
    hide(aggregates);
    hide(grouped_by);
    hide(read_all);
    hide(all_heed);
    hide(aggs_heed);
    hide(some_of);
    hide(behind);
    hide(those);
    reveal(group);
    let n = a.len();
    assert(b.len() == n) by {
        reveal(tables_near);
    }
    grouped_near(by, own, a, b, at.part(0), n);
    lemma_grouped(by, a, at.part(0), n);
    if let Ok(found) = grouped_by(by, a, at.part(0), n) {
        let alone = found.alone.map_values(|i: int| Group { values: Seq::empty(), rows: seq![i] });
        assert(all(alone, hold_below(n))) by {
            reveal(all);
        }
        all_both(found.groups, alone, hold_below(n));
        assert(all(seq![Group { values: Seq::empty(), rows: Seq::<int>::empty() }], hold_below(n)))
            by {
            reveal(all);
        }
        assert forall|rows: Seq<int>| all(rows, below(n)) implies #[trigger] behind(those(a, rows))
            == behind(those(b, rows)) by {
            those_near(a, b, rows, own);
            behind_near(those(a, rows), those(b, rows), own);
        }
        assert forall|site: Site, rows: Seq<int>| all(rows, below(n)) implies #[trigger] all(
            some_of(e, site, rows),
            below(n),
        ) by {
            lemma_some_of(e, site, rows, n);
        }
        let turn = at.part(3).site;
        assert forall|rows: Seq<int>, here: Scope|
            all(rows, below(n)) implies #[trigger] aggregates(e, aggs, a, rows, turn, here)
            == aggregates(e, aggs, b, rows, turn, here) by {
            aggregates_near(e, aggs, own, a, b, rows, turn, here);
        }
        assert forall|rows: Seq<int>| #[trigger]
            all(rows, below(n)) && rows.len() == 1 implies read_all(
            by.terms,
            at.part(0).on(rows[0] as nat, a[rows[0]].row),
        ) == read_all(by.terms, at.part(0).on(rows[0] as nat, b[rows[0]].row)) by {
            lemma_one(rows, below(n), 0);
            let i = rows[0];
            assert(near(a[i].row, b[i].row, own)) by {
                reveal(tables_near);
            }
            let here = at.part(0).on(i as nat, a[i].row);
            read_all_near(by.terms, own, here, a[i].row, b[i].row);
            assert(Scope { row: a[i].row, ..here } == here);
            assert(Scope { row: b[i].row, ..here } == at.part(0).on(i as nat, b[i].row));
        }
        let every = found.groups + alone;
        let every = if every.len() == 0 && names.len() == 0 && on_empty == Some(OnEmpty::Row) {
            seq![Group { values: Seq::empty(), rows: Seq::empty() }]
        } else {
            every
        };
        let mixed = shuffled(e, at.site.at(Crumb::Part(1)), every);
        let (kept, may_lack) = match max_groups {
            Some(most) if most < every.len() => (
                mixed.take(most as int),
                past == Some(PastGroups::Partial),
            ),
            _ => (every, false),
        };
        assert(all(kept, hold_below(n))) by {
            broadcast use {all_shuffled, all_take};

            assert(all(every, hold_below(n)));
            assert(mixed.len() == every.len());
        }
        assert forall|k: int| 0 <= k < kept.len() implies {
            let g = #[trigger] kept[k];
            let site = at.part(2).part(k as nat).site;
            &&& all(g.rows, below(n))
            &&& all(some_of(e, site, g.rows), below(n))
        } by {
            in_a_group(kept, k, n);
        }
        broadcast use each_row_same;

    }
}

} // verus!
