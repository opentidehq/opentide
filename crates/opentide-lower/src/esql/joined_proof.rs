//! What a query gives behind a `FROM` with subqueries: the union that
//! [`from_command`](super::stages::from_command) says of the rows of its indices and of what
//! each subquery gives.
//!
//! [`several_proof`](super::several_proof) says what its plan gives: the rows of each part, one
//! part after the other. Here those are told as the meaning tells them, where the parts know
//! their columns alike.
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::Source;
use opentide_semantics::env::{Scope, Table, Tuple, is_order};
use opentide_semantics::json::Json;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, one, value_at};
use vstd::prelude::*;

use super::columns_proof::{
    apart, known_to, lemma_stored_kinds, lemma_unsorted_at, no_other, row_stands, seen, stands_for,
    tidy, tidy_row,
};
use super::meaning::{Columns, stored};
use super::meant_proof::looks_like;
use super::sorted_proof::{allowed, in_turn, turned, unsorted};
use super::sources_proof::{from_columns, from_may, metadata_of, reads_well};
use super::staged::{How, gives, gives_so, is_read};
use super::stages::{
    Flow, Told, all_rows, elsewhere, emptied, from_command, from_union, indexed, nulled,
    nulled_columns, picks, rearranged, source_columns, two_types, union_columns,
};
use super::united_proof::{
    Part, alike, cols_in, lemma_union_alike, of_one_shape, one_of_each, rows_of_each,
};
use super::value::doubled;
use crate::made::says_plan;

verus! {

// What the plan gives -----------------------------------------------------------------------
/// Whether every row has only columns that the query has.
pub(super) open spec fn all_tidy(cols: Columns, rows: Table) -> bool {
    forall|k: int| 0 <= k < rows.len() ==> tidy_row(cols, (#[trigger] rows[k]).row)
}

/// Whether these are the rows of some tables, one table after the other, in an order.
pub(super) open spec fn put_so(subs: Seq<Flow>, found: Seq<int>, rows: Table) -> bool {
    is_order(found, all_rows(subs).len()) && rows == in_turn(all_rows(subs), found)
}

/// The tables that a `FROM` with subqueries may give: the rows of its parts in some order.
pub(super) open spec fn joined_may(parts: Seq<Part>, cols: Columns, series: bool) -> spec_fn(
    Flow,
) -> bool {
    |f: Flow|
        {
            &&& f.cols == cols
            &&& f.series == series
            &&& apart(cols)
            &&& alike(parts[0].cols, cols)
            &&& exists|subs: Seq<Flow>, found: Seq<int>|
                one_of_each(parts, subs) && all_tidy(cols, all_rows(subs)) && #[trigger] put_so(
                    subs,
                    found,
                    f.rows,
                )
        }
}

/// A plan that gives the rows of the parts gives them in any order, and all of them tidy.
pub(super) proof fn lemma_gives_joined(
    j: Json,
    h: How,
    parts: Seq<Part>,
    cols: Columns,
    series: bool,
)
    requires
        gives(j, h, cols, series, rows_of_each(parts)),
        tidy(j, h, cols),
        alike(parts[0].cols, cols),
    ensures
        gives(j, h, cols, series, turned(Seq::empty(), joined_may(parts, cols, series))),
{
    let whole = turned(Seq::empty(), joined_may(parts, cols, series));
    reveal(gives);
    reveal(tidy);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(j, p) && is_read(h, w) implies #[trigger] gives_so(
        p,
        h,
        w,
        at,
        cols,
        series,
        whole,
    ) by {
        assert(gives_so(p, h, w, at, cols, series, rows_of_each(parts)));
        let rows = table(w, p, at)->Ok_0;
        let f = Flow { cols, rows, series };
        let subs = choose|subs: Seq<Flow>| #[trigger]
            one_of_each(parts, subs) && f.rows == all_rows(subs);
        assert(all_tidy(cols, all_rows(subs)));
        assert forall|found: Seq<int>| #[trigger] allowed(Seq::empty(), f.rows, found) implies (
        joined_may(parts, cols, series))(Flow { rows: in_turn(f.rows, found), ..f }) by {
            let g = Flow { rows: in_turn(f.rows, found), ..f };
            assert(is_order(found, all_rows(subs).len()));
            assert(put_so(subs, found, g.rows));
            assert(one_of_each(parts, subs) && all_tidy(cols, all_rows(subs)));
            assert(apart(cols) && alike(parts[0].cols, cols));
            assert(g.cols == cols && g.series == series);
        }
        assert(whole(f));
    }
}

// The same, as it is meant ------------------------------------------------------------------
/// Whether two rows are of the same events and read alike in columns that are stored as `cols`
/// says.
spec fn same_there(cols: Columns, a: Tuple, b: Tuple) -> bool {
    a.behind == b.behind && forall|name: Text|
        known_to(cols, name) ==> one(value_at(a.row, #[trigger] stored(cols, name))) == one(
            value_at(b.row, stored(cols, name)),
        )
}

/// Whether two tables have such rows, one for one.
spec fn same_rows(cols: Columns, a: Table, b: Table) -> bool {
    a.len() == b.len() && forall|k: int|
        0 <= k < a.len() ==> same_there(cols, #[trigger] a[k], b[k])
}

/// Tables that are so one for one are so together.
proof fn lemma_same_flat(cols: Columns, a: Seq<Table>, b: Seq<Table>)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> same_rows(cols, #[trigger] a[i], b[i]),
    ensures
        same_rows(cols, a.flatten(), b.flatten()),
    decreases a.len(),
{
    hide(same_there);
    if a.len() > 0 {
        let (rest, more) = (a.drop_first(), b.drop_first());
        assert forall|i: int| 0 <= i < rest.len() implies same_rows(
            cols,
            #[trigger] rest[i],
            more[i],
        ) by {
            assert(same_rows(cols, a[i + 1], b[i + 1]));
        }
        lemma_same_flat(cols, rest, more);
        assert(same_rows(cols, a[0], b[0]));
        let (x, y) = (rest.flatten(), more.flatten());
        assert(a.flatten() == a[0] + x);
        assert(b.flatten() == b[0] + y);
        assert forall|k: int| 0 <= k < (a[0] + x).len() implies same_there(
            cols,
            #[trigger] (a[0] + x)[k],
            (b[0] + y)[k],
        ) by {
            if k >= a[0].len() {
                assert(same_there(cols, x[k - a[0].len()], y[k - a[0].len()]));
            } else {
                assert(same_there(cols, a[0][k], b[0][k]));
            }
        }
    }
}

/// The columns of a `FROM` of indices, as the meaning has them and as the lowering has them.
proof fn lemma_source_alike(of: Source, ecs: bool)
    requires
        super::sources_proof::says_ecs(of, ecs),
    ensures
        alike(
            source_columns(metadata_of(of.indices@), metadata_of(of.metadata@)),
            from_columns(metadata_of(of.metadata@), ecs),
        ),
{
}

/// The table of the indices of a `FROM`, as it is meant, with its rows in the order that the plan
/// gives them.
proof fn lemma_main_meant(t: Told, of: Source, ecs: bool, cols: Columns, got: Flow) -> (rows: Table)
    requires
        reads_well(t, of, ecs),
        got.cols == from_columns(metadata_of(of.metadata@), ecs),
        alike(got.cols, cols),
        apart(cols),
        turned(Seq::empty(), from_may(t, of))(got),
    ensures
        indexed(t, metadata_of(of.indices@), metadata_of(of.metadata@), rows),
        same_rows(cols, rows, got.rows),
{
    let n = got.rows.len();
    let found = Seq::new(n, |i: int| i);
    assert(allowed(Seq::empty(), got.rows, found));
    let last = Flow { rows: in_turn(got.rows, found), ..got };
    let meant = choose|meant: Flow| #[trigger]
        from_command(t, of, Seq::empty(), meant) && stands_for(meant, last);
    lemma_source_alike(of, ecs);
    assert forall|k: int| 0 <= k < n implies same_there(
        cols,
        #[trigger] meant.rows[k],
        got.rows[k],
    ) by {
        assert(last.rows[k].row == unsorted(got.rows[k].row));
        assert(row_stands(meant.cols, meant.rows[k].row, last.cols, last.rows[k].row));
        assert forall|name: Text| known_to(cols, name) implies one(
            value_at(meant.rows[k].row, #[trigger] stored(cols, name)),
        ) == one(value_at(got.rows[k].row, stored(cols, name))) by {
            assert(known_to(last.cols, name));
            assert(seen(meant.cols, meant.rows[k].row, name) == seen(
                last.cols,
                last.rows[k].row,
                name,
            ));
            assert(stored(meant.cols, name) == stored(last.cols, name));
            assert(stored(last.cols, name) == stored(cols, name));
            lemma_stored_kinds(cols, name);
            lemma_unsorted_at(got.rows[k].row, stored(cols, name));
        }
    }
    meant.rows
}

/// A union of parts that know their columns alike has no column that is null for its types.
proof fn lemma_none_nulled(parts: Seq<Flow>)
    requires
        of_one_shape(parts.map_values(|p: Flow| p.cols)),
    ensures
        nulled(parts.map_values(|p: Flow| p.cols), Set::empty()),
        nulled_columns(union_columns(parts.map_values(|p: Flow| p.cols)), Set::empty())
            == union_columns(parts.map_values(|p: Flow| p.cols)),
        parts.map_values(|p: Flow| emptied(p, Set::empty())) == parts,
{
    let cols = parts.map_values(|p: Flow| p.cols);
    assert forall|name: Text| !#[trigger] two_types(cols, name) by {
        assert forall|i: int, j: int| 0 <= i < j < cols.len() implies super::stages::part_type(
            #[trigger] cols[i],
            name,
        ) == super::stages::part_type(#[trigger] cols[j], name) by {
            assert(alike(cols[i], cols[0]) && alike(cols[j], cols[0]));
            assert(super::fits::named_type(cols[i], name) == super::fits::named_type(
                cols[0],
                name,
            ));
            assert(super::fits::named_type(cols[j], name) == super::fits::named_type(
                cols[0],
                name,
            ));
        }
    }
    let u = union_columns(cols);
    assert(nulled_columns(u, Set::empty()).known =~= u.known);
    assert forall|i: int| 0 <= i < parts.len() implies emptied(#[trigger] parts[i], Set::empty())
        == parts[i] by {
        let p = parts[i];
        assert forall|k: int| 0 <= k < p.rows.len() implies (#[trigger] emptied(
            p,
            Set::empty(),
        ).rows[k]) == p.rows[k] by {
            lemma_all_kept(p.rows[k].row, elsewhere(p.cols, Set::empty()));
        }
        assert(emptied(p, Set::empty()).rows =~= p.rows);
    }
    assert(parts.map_values(|p: Flow| emptied(p, Set::empty())) =~= parts);
}

/// A row of which everything is kept stays as it is.
proof fn lemma_all_kept(row: Record, kept: spec_fn((Text, opentide_semantics::value::Value)) -> bool)
    requires
        forall|e: (Text, opentide_semantics::value::Value)| #[trigger] kept(e),
    ensures
        row.filter(kept) == row,
    decreases row.len(),
{
    reveal(Seq::filter);
    if row.len() > 0 {
        lemma_all_kept(row.drop_last(), kept);
        assert(kept(row.last()));
        assert(row.drop_last().push(row.last()) =~= row);
    } else {
        assert(row.filter(kept) =~= row);
    }
}

/// Tables that have the same rows, each in the same order, in columns of one shape.
spec fn told_alike(cols: Columns, meant: Seq<Flow>, subs: Seq<Flow>) -> bool {
    &&& meant.len() == subs.len()
    &&& of_one_shape(meant.map_values(|p: Flow| p.cols))
    &&& alike(meant[0].cols, cols)
    &&& forall|i: int|
        0 <= i < subs.len() ==> same_rows(cols, (#[trigger] meant[i]).rows, subs[i].rows)
}

/// The union of some tables, and the same rows as a plan gives them.
proof fn lemma_union_like(
    meant: Seq<Flow>,
    subs: Seq<Flow>,
    found: Seq<int>,
    got: Flow,
) -> (after: Flow)
    requires
        told_alike(got.cols, meant, subs),
        apart(got.cols),
        all_tidy(got.cols, all_rows(subs)),
        put_so(subs, found, got.rows),
    ensures
        from_union(meant, after),
        after.series == got.series,
        looks_like(after, got),
{
    let cols = got.cols;
    let of = meant.map_values(|p: Flow| p.cols);
    let u = union_columns(of);
    lemma_union_alike(of);
    lemma_none_nulled(meant);
    assert(of[0] == meant[0].cols);
    let (whole, had) = (all_rows(meant), all_rows(subs));
    let (a, b) = (meant.map_values(|p: Flow| p.rows), subs.map_values(|p: Flow| p.rows));
    assert forall|i: int| 0 <= i < a.len() implies same_rows(cols, #[trigger] a[i], b[i]) by {
        assert(same_rows(cols, meant[i].rows, subs[i].rows));
    }
    lemma_same_flat(cols, a, b);
    assert(same_rows(cols, whole, had));
    crate::told::lemma_is_order(found, had.len());
    let rows = Seq::new(found.len(), |k: int| whole[found[k]]);
    assert(picks(whole, rows, found));
    assert(rearranged(whole, rows));
    let after = Flow { cols: u, rows, series: got.series };
    assert(from_union(meant, after)) by {
        assert(nulled(of, Set::empty()));
    }
    assert forall|k: int| 0 <= k < rows.len() implies (#[trigger] rows[k]).behind
        == got.rows[k].behind && row_stands(u, rows[k].row, cols, got.rows[k].row) by {
        let i = found[k];
        assert(found.contains(i));
        assert(0 <= i < had.len());
        assert(same_there(cols, whole[i], had[i]));
        assert(got.rows[k].row == unsorted(had[i].row));
        assert(tidy_row(cols, had[i].row));
        assert forall|name: Text| #[trigger]
            known_to(cols, name) && seen(u, rows[k].row, name) == seen(cols, got.rows[k].row, name)
                || !known_to(cols, name) && value_at(got.rows[k].row, doubled(name)) is Missing by {
            lemma_stored_kinds(cols, name);
            assert(stored(u, name) == stored(of[0], name));
            assert(stored(of[0], name) == stored(cols, name));
            lemma_unsorted_at(had[i].row, stored(cols, name));
            lemma_unsorted_at(had[i].row, doubled(name));
            assert(no_other(cols, had[i].row));
        }
    }
    assert forall|name: Text| #[trigger] known_to(cols, name) implies super::fits::named_type(
        u,
        name,
    ) == super::fits::named_type(cols, name) && super::fits::said_single(u, name)
        == super::fits::said_single(cols, name) by {
        assert(super::fits::named_type(u, name) == super::fits::named_type(of[0], name));
        assert(super::fits::said_single(u, name) == super::fits::said_single(of[0], name));
    }
    assert forall|name: Text| #[trigger] known_to(u, name) implies known_to(cols, name) by {
        assert(super::united_proof::has(u, name) == super::united_proof::has(of[0], name));
        assert(super::united_proof::has(of[0], name) == super::united_proof::has(cols, name));
    }
    after
}

/// **A `FROM` with subqueries.** Of tables that its parts may give, the plan gives what
/// [`from_command`] says, where the parts know their columns alike.
pub(super) proof fn lemma_joined_meant(
    t: Told,
    of: Source,
    ecs: bool,
    parts: Seq<Part>,
    subs: Seq<Flow>,
    found: Seq<int>,
    got: Flow,
) -> (after: Flow)
    requires
        of.indices@.len() > 0 ==> {
            &&& reads_well(t, of, ecs)
            &&& parts[0].may == turned(Seq::empty(), from_may(t, of))
            &&& parts[0].cols == from_columns(metadata_of(of.metadata@), ecs)
        },
        of.subqueries@.len() > 0,
        parts.len() == of.subqueries@.len() + super::several_proof::count_main(of),
        of_one_shape(cols_in(parts)),
        alike(parts[0].cols, got.cols),
        got.series == of.is_series,
        one_of_each(parts, subs),
        apart(got.cols),
        all_tidy(got.cols, all_rows(subs)),
        put_so(subs, found, got.rows),
    ensures
        from_command(t, of, subs.skip(super::several_proof::count_main(of)), after),
        looks_like(after, got),
{
    let cols = got.cols;
    let main = super::several_proof::count_main(of);
    let rest = subs.skip(main);
    let (indices, metadata) = (metadata_of(of.indices@), metadata_of(of.metadata@));
    let of_main = source_columns(indices, metadata);
    assert(rest.len() == of.subqueries@.len());
    assert forall|i: int| 0 <= i < subs.len() implies alike(#[trigger] subs[i].cols, cols) by {
        assert(subs[i].cols == parts[i].cols);
        assert(cols_in(parts)[i] == parts[i].cols && cols_in(parts)[0] == parts[0].cols);
        assert(alike(cols_in(parts)[i], cols_in(parts)[0]));
        lemma_alike_trans(parts[i].cols, parts[0].cols, cols);
    }
    let (rows, meant) = if main == 1 {
        assert((parts[0].may)(subs[0]));
        let rows = lemma_main_meant(t, of, ecs, cols, subs[0]);
        lemma_source_alike(of, ecs);
        lemma_alike_trans(of_main, subs[0].cols, cols);
        (rows, seq![Flow { cols: of_main, rows, series: false }] + rest)
    } else {
        (lemma_indexed_some(t, indices, metadata), rest)
    };
    let shape = meant.map_values(|p: Flow| p.cols);
    assert forall|i: int| 0 <= i < shape.len() implies alike(#[trigger] shape[i], shape[0])
        && alike(shape[i], cols) by {
        assert(alike(shape[i], cols)) by {
            if i >= main {
                assert(shape[i] == subs[i].cols);
            }
        }
        assert(alike(shape[0], cols)) by {
            if 0 >= main {
                assert(shape[0] == subs[0].cols);
            }
        }
        lemma_alike_back(shape[0], cols);
        lemma_alike_trans(shape[i], cols, shape[0]);
    }
    assert forall|i: int| 0 <= i < subs.len() implies same_rows(
        cols,
        (#[trigger] meant[i]).rows,
        subs[i].rows,
    ) by {
        if i >= main {
            assert(meant[i] == subs[i]);
        }
    }
    let after = lemma_union_like(meant, subs, found, got);
    assert(indexed(t, indices, metadata, rows));
    assert(of.indices@.map_values(|s: String| s@) == indices);
    assert(of.metadata@.map_values(|s: String| s@) == metadata);
    assert(indices.len() == of.indices@.len());
    after
}

/// The events of some indices are some table.
proof fn lemma_indexed_some(t: Told, indices: Seq<Text>, metadata: Seq<Text>) -> (rows: Table)
    ensures
        indexed(t, indices, metadata, rows),
{
    let chosen = t.events.filter(
        |v: opentide_semantics::env::Event| opentide_semantics::nodes::named(indices, v.source),
    );
    let all = chosen.map_values(
        |v: opentide_semantics::env::Event|
            Tuple {
                row: super::stages::read_row(t, metadata, opentide_semantics::nodes::event_row(v)),
                behind: set![v.id],
            },
    );
    assert(picks(all, all, Seq::new(all.len(), |i: int| i)));
    all
}

/// Columns that are known alike as others are known as those.
proof fn lemma_alike_trans(a: Columns, b: Columns, c: Columns)
    requires
        alike(a, b),
        alike(b, c),
    ensures
        alike(a, c),
{
}

/// Columns that are known alike are so both ways.
proof fn lemma_alike_back(a: Columns, b: Columns)
    requires
        alike(a, b),
    ensures
        alike(b, a),
{
}

} // verus!
