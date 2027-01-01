//! What an `INLINE STATS` of which no key is a list gives: the statement that
//! [`Lower::inline_window`](super::expr::Lower::inline_window) owes, and what it asks. Not proved
//! yet: `one_window`, which it calls, is trusted with it, and nothing proved calls either.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5242
use opentide_esql::reading::Stats;
use opentide_semantics::env::{Env, Site, Table, Tuple};
use opentide_semantics::json::Json;
use opentide_semantics::keys::Group;
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Value, one, over};
use vstd::prelude::*;

use super::expr::Lower;
use super::fits::cols_of;
use super::meaning::Columns;
use super::staged::How;
use super::stages::{
    Flow, Told, field_is, group_values, inline_command, key_columns, keyed_row, on, put_all,
    stats_groups, titles,
};
use super::stats_over_proof::reads_alike;
use super::stats_proof::{
    call_in, differs, estimates_ok, key_values, lemma_field_is, lemma_groups, stats_ready,
    stats_row_ok,
};
use super::stats_whole::wide::is_of_field;
use super::stats_whole::{covers_stats, quiet_keys};
use crate::told::groups::each::beside::{is_beside, is_of_groups};
use crate::told::groups::each::is_told;
use crate::told::groups::{counted, is_grouped, keys_by};
use crate::words::{ListKey, MissingKey};

verus! {

/// Rows that read as those that `inline_command` says of the rows before: the same columns,
/// series and number of rows, and each row reads alike, behind the same events.
pub(super) open spec fn inline_step(t: Told, of: Stats) -> spec_fn(Flow, Flow) -> bool {
    |before: Flow, after: Flow|
        exists|bare: Flow|
            {
                &&& #[trigger] inline_command(t, of.by@, of.gives@, before, bare)
                &&& after.cols == bare.cols
                &&& after.series == bare.series
                &&& after.rows.len() == bare.rows.len()
                &&& forall|i: int|
                    0 <= i < after.rows.len() ==> reads_alike(
                        (#[trigger] after.rows[i]).row,
                        bare.rows[i].row,
                        Seq::empty(),
                    ) && after.rows[i].behind == bare.rows[i].behind
            }
}

/// Held of the engine, where an `INLINE STATS` has a `COUNT_DISTINCT`: it counts the values of
/// a group once and gives each row of the group that number, where a module's `window` takes
/// the estimate of each row at a place of its own. So the place makes no difference.
pub(super) open spec fn counts_once(t: Told, of: Stats) -> bool {
    (exists|i: int| 0 <= i < of.gives@.len() && differs(call_in((#[trigger] of.gives@[i]).value)))
        ==> forall|a: Site, b: Site, v: Value|
        #![trigger (t.env.estimates)(a, v), (t.env.estimates)(b, v)]
        (t.env.estimates)(a, v) == (t.env.estimates)(b, v)
}

/// What is asked of the query, of the rows that come in and of the engine: what a `STATS` asks,
/// and [`counts_once`]. Nothing is asked of a plan that is only said to exist.
pub(super) open spec fn window_ready(h: How, l: Lower<'_>, input: Json, of: Stats) -> bool {
    let cols = cols_of(l.env);
    &&& h.t.text == l.text@
    &&& h.named == l.s.named()
    &&& stats_ready(h.t, cols, of)
    &&& quiet_keys(h.t, cols, of)
    &&& covers_stats(input, h, cols, of)
    &&& counts_once(h.t, of)
}

/// One row of the window: the groups of its partition are those of the `STATS`, and what
/// stands beside a row is what the fields say of a group that holds it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_window_row(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    e: Env,
    partition: means::Keyed,
    aggs: Seq<means::Aggregate>,
    place: Seq<int>,
    reads: Seq<Option<spec_fn(Record) -> Value>>,
    onlys: Seq<Option<spec_fn(Record) -> bool>>,
    groups: Seq<Group>,
    i: int,
    row: Tuple,
) -> (r: (int, Seq<Value>))
    requires
        t.env == e,
        estimates_ok(t, cols, of, rows),
        stats_ready(t, cols, of),
        forall|k: int|
            0 <= k < rows.len() ==> stats_row_ok(t, cols, of, rows, (#[trigger] rows[k]).row),
        reads.len() == aggs.len() && onlys.len() == aggs.len(),
        place.len() == of.gives@.len(),
        forall|n: int|
            0 <= n < place.len() ==> is_of_field(
                t,
                cols,
                of,
                aggs,
                reads,
                onlys,
                n,
                #[trigger] place[n],
            ),
        partition.missing == Some(means::Choice::Set(MissingKey::Same)),
        partition.list == means::Choice::Set(ListKey::Whole),
        forall|n: int, k: int|
            #![trigger rows[n], of.by@[k]]
            0 <= n < rows.len() && 0 <= k < of.by@.len() ==> !(on(
                t,
                cols,
                rows[n].row,
                of.by@[k].value,
            ) is List),
        is_grouped(rows, keys_by(e, partition, key_values(t, cols, of.by@)), groups),
        0 <= i < rows.len(),
        is_of_groups(e, rows, aggs, reads, onlys, groups, i, row),
    ensures
        stats_groups(t, cols, rows, of.by@, of.gives@, groups),
        0 <= r.0 < groups.len(),
        groups[r.0].rows.contains(i),
        r.1.len() == aggs.len(),
        row.behind == rows[i].behind,
        row.row == over(rows[i].row, Seq::new(aggs.len(), |k: int| (aggs[k].name, r.1[k]))),
        group_values(
            t,
            cols,
            rows,
            of.by@,
            of.gives@,
            groups[r.0],
            Seq::new(of.gives@.len(), |n: int| one(r.1[place[n]])),
        ),
{
    hide(stats_ready);
    hide(estimates_ok);
    hide(stats_row_ok);
    hide(is_told);
    let values = key_values(t, cols, of.by@);
    let keys = if of.by@.len() == 0 {
        means::Keyed { terms: partition.terms, missing: None, list: partition.list }
    } else {
        partition
    };
    assert(keys_by(e, keys, values) =~= keys_by(e, partition, values));
    lemma_groups(t, cols, of, rows, e, keys, of.by@.len() == 0, groups);
    let g = choose|g: int|
        0 <= g < groups.len() && (#[trigger] groups[g]).rows.contains(i) && is_beside(
            e,
            rows,
            aggs,
            reads,
            onlys,
            groups[g].rows,
            i,
            row,
        );
    let group = groups[g];
    let said = choose|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> is_told(
                e,
                aggs[k],
                rows,
                counted(rows, group.rows, onlys[k]),
                reads[k],
                #[trigger] said[k],
            )) && row.row == over(
            rows[i].row,
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        );
    assert forall|k: int| 0 <= k < group.rows.len() implies 0 <= #[trigger] group.rows[k]
        < rows.len() by {
        assert(groups[g].rows.contains(group.rows[k]));
    }
    let key_row = put_all(Seq::empty(), titles(t, of.by@), group.values);
    let members = group.rows.map_values(|n: int| keyed_row(t, cols, rows, of.by@, rows[n].row));
    let got = Seq::new(of.gives@.len(), |n: int| one(said[place[n]]));
    assert forall|n: int| 0 <= n < of.gives@.len() implies field_is(
        t,
        key_columns(t, cols, of.by@, false, cols),
        of.by@,
        of.gives@[n],
        members,
        key_row,
        #[trigger] got[n],
    ) by {
        let m = place[n];
        assert(is_of_field(t, cols, of, aggs, reads, onlys, n, m));
        assert(is_told(e, aggs[m], rows, counted(rows, group.rows, onlys[m]), reads[m], said[m]));
        lemma_field_is(t, cols, of, rows, e, aggs[m], n, group.rows, key_row, said[m]);
    }
    (g, said)
}

} // verus!
