//! What a query gives behind a `FROM` with subqueries: the union that
//! [`from_command`](super::stages::from_command) says of the rows of its indices and of what
//! each subquery gives.
//!
//! [`several_proof`](super::several_proof) says what its plan gives: the rows of each part, one
//! part after the other. Here those are told as the meaning tells them.
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::Source;
use opentide_semantics::env::{Scope, Table, Tuple, is_order};
use opentide_semantics::json::Json;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Text, Value, value_at};
use vstd::prelude::*;

use super::columns_proof::{
    apart, known_to, lemma_stored_kinds, lemma_unsorted_at, no_other, row_stands, seen, stands_for,
    tidy, tidy_row,
};
use super::homed_proof::{may_null, united_may};
use super::meaning::{Columns, stored};
use super::meant_proof::looks_like;
use super::sorted_proof::{allowed, in_turn, turned, unsorted};
use super::sources_proof::{from_columns, from_may, lemma_from_columns, metadata_of, reads_well};
use super::staged::{How, gives, gives_so, is_read};
use super::stages::{
    Flow, Told, all_typed, all_united, cell, from_command, from_union, indexed, is_named, may_have,
    nulled, of_events, part_single, part_type, picks, rearranged, row_united, source_columns,
    table_united, two_types, type_unsaid, union_typed, unites,
};
use super::united_proof::{Part, cols_in, one_of_each};
use super::value::{Ty, doubled};
use crate::made::says_plan;

verus! {

// What the plan gives -----------------------------------------------------------------------
/// Whether every row has only columns that the query has.
pub(super) open spec fn all_tidy(cols: Columns, rows: Table) -> bool {
    forall|k: int| 0 <= k < rows.len() ==> tidy_row(cols, (#[trigger] rows[k]).row)
}

/// Whether these are the rows of some tables, one table after the other, in an order.
pub(super) open spec fn put_so(tables: Seq<Table>, found: Seq<int>, rows: Table) -> bool {
    is_order(found, tables.flatten().len()) && rows == in_turn(tables.flatten(), found)
}

/// Whether these are tables of the parts, with each of their columns where the union has it.
pub(super) open spec fn come_united(
    parts: Seq<Part>,
    cols: Columns,
    subs: Seq<Flow>,
    names: Set<Text>,
    tables: Seq<Table>,
) -> bool {
    &&& one_of_each(parts, subs)
    &&& nulled(cols_in(parts), names)
    &&& all_united(subs, cols, names, tables)
    &&& all_tidy(cols, tables.flatten())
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
            &&& unites(cols_in(parts), true, cols)
            &&& exists|subs: Seq<Flow>, names: Set<Text>, tables: Seq<Table>, found: Seq<int>|
                #[trigger] come_united(parts, cols, subs, names, tables) && #[trigger] put_so(
                    tables,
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
        gives(j, h, cols, series, united_may(parts, cols, true)),
        tidy(j, h, cols),
        unites(cols_in(parts), true, cols),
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
        assert(gives_so(p, h, w, at, cols, series, united_may(parts, cols, true)));
        let rows = table(w, p, at)->Ok_0;
        let f = Flow { cols, rows, series };
        let (subs, names, tables) = choose|subs: Seq<Flow>, names: Set<Text>, tables: Seq<Table>|
            {
                &&& one_of_each(parts, subs)
                &&& may_null(cols_in(parts), true, names)
                &&& #[trigger] all_united(subs, cols, names, tables)
                &&& f.rows == tables.flatten()
            };
        assert(come_united(parts, cols, subs, names, tables));
        assert forall|found: Seq<int>| #[trigger] allowed(Seq::empty(), f.rows, found) implies (
        joined_may(parts, cols, series))(Flow { rows: in_turn(f.rows, found), ..f }) by {
            let g = Flow { rows: in_turn(f.rows, found), ..f };
            assert(is_order(found, tables.flatten().len()));
            assert(put_so(tables, found, g.rows));
            assert(g.cols == cols && g.series == series);
        }
        assert(whole(f));
    }
}

// The same, as it is meant ------------------------------------------------------------------
/// Whether the rows of a table read alike in the columns of two parts that have the same.
spec fn same_rows(a: Columns, x: Table, b: Columns, y: Table) -> bool {
    x.len() == y.len() && forall|k: int|
        0 <= k < x.len() ==> (#[trigger] x[k]).behind == y[k].behind && forall|name: Text|
            may_have(b, name) ==> #[trigger] cell(a, x[k].row, name) == cell(b, y[k].row, name)
}

/// Whether two parts have the same columns, whatever their names in the rows.
spec fn same_part(a: Columns, b: Columns) -> bool {
    &&& a.open == b.open
    &&& a.ecs == b.ecs
    &&& forall|name: Text| #[trigger] is_named(a, name) == is_named(b, name)
    &&& forall|name: Text| #[trigger] part_type(a, name) == part_type(b, name)
    &&& forall|name: Text| #[trigger] part_single(a, name) == part_single(b, name)
}

/// A union asks of its parts only that.
proof fn lemma_same_unites(a: Seq<Columns>, b: Seq<Columns>, of: Columns, names: Set<Text>)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> same_part(#[trigger] a[i], b[i]),
        unites(a, true, of),
        nulled(a, names),
    ensures
        unites(b, true, of),
        nulled(b, names),
{
    assert forall|i: int, name: Text| 0 <= i < a.len() implies {
        &&& #[trigger] may_have(a[i], name) == may_have(b[i], name)
        &&& is_named(a[i], name) == is_named(b[i], name)
        &&& part_type(a[i], name) == part_type(b[i], name)
        &&& part_single(a[i], name) == part_single(b[i], name)
    } by {
        assert(same_part(a[i], b[i]));
        assert(is_named(a[i], name) == is_named(b[i], name));
    }
    assert forall|i: int| 0 <= i < a.len() implies (#[trigger] a[i]).open == b[i].open && a[i].ecs
        == b[i].ecs by {
        assert(same_part(a[i], b[i]));
    }
    lemma_same_types(a, b);
    assert forall|name: Text| #[trigger]
        is_named(of, name) == exists|i: int| 0 <= i < b.len() && is_named(#[trigger] b[i], name) by {
        if is_named(of, name) {
            let i = choose|i: int| 0 <= i < a.len() && is_named(#[trigger] a[i], name);
            assert(may_have(a[i], name) == may_have(b[i], name));
            assert(is_named(b[i], name));
        }
        if exists|i: int| 0 <= i < b.len() && is_named(#[trigger] b[i], name) {
            let i = choose|i: int| 0 <= i < b.len() && is_named(#[trigger] b[i], name);
            assert(may_have(a[i], name) == may_have(b[i], name));
            assert(is_named(a[i], name));
        }
    }
    assert forall|name: Text| may_have(of, name) implies union_typed(
        b,
        true,
        name,
        #[trigger] part_type(of, name),
    ) by {
        assert(union_typed(a, true, name, part_type(of, name)));
    }
    assert forall|name: Text| #[trigger]
        part_single(of, name) implies forall|i: int|
        0 <= i < b.len() && may_have(#[trigger] b[i], name) ==> part_single(b[i], name) by {
        assert forall|i: int| 0 <= i < b.len() && may_have(
            #[trigger] b[i],
            name,
        ) implies part_single(b[i], name) by {
            assert(may_have(a[i], name));
            assert(part_single(a[i], name));
        }
    }
    assert(of.open == exists|i: int| 0 <= i < b.len() && (#[trigger] b[i]).open) by {
        if exists|i: int| 0 <= i < a.len() && (#[trigger] a[i]).open {
            let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]).open;
            assert(b[i].open);
        }
        if exists|i: int| 0 <= i < b.len() && (#[trigger] b[i]).open {
            let i = choose|i: int| 0 <= i < b.len() && (#[trigger] b[i]).open;
            assert(a[i].open);
        }
    }
    assert(of.ecs == (of.open && forall|i: int|
        0 <= i < b.len() && (#[trigger] b[i]).open ==> b[i].ecs)) by {
        if of.ecs {
            assert forall|i: int| 0 <= i < b.len() && (#[trigger] b[i]).open implies b[i].ecs by {
                assert(a[i].open);
            }
        } else if of.open {
            let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]).open && !a[i].ecs;
            assert(b[i].open && !b[i].ecs);
        }
    }
}

/// So are their types.
proof fn lemma_same_types(a: Seq<Columns>, b: Seq<Columns>)
    requires
        a.len() == b.len(),
        forall|i: int, name: Text|
            0 <= i < a.len() ==> #[trigger] may_have(a[i], name) == may_have(b[i], name)
                && part_type(a[i], name) == part_type(b[i], name),
    ensures
        forall|name: Text|
            #![trigger two_types(a, name)]
            #![trigger two_types(b, name)]
            two_types(a, name) == two_types(b, name),
        forall|name: Text|
            #![trigger type_unsaid(a, name)]
            #![trigger type_unsaid(b, name)]
            type_unsaid(a, name) == type_unsaid(b, name),
        forall|name: Text, ty: Ty|
            #![trigger all_typed(a, name, ty)]
            #![trigger all_typed(b, name, ty)]
            all_typed(a, name, ty) == all_typed(b, name, ty),
{
    lemma_same_way(a, b);
    assert forall|i: int, name: Text| 0 <= i < b.len() implies #[trigger] may_have(b[i], name)
        == may_have(a[i], name) && part_type(b[i], name) == part_type(a[i], name) by {
        assert(may_have(a[i], name) == may_have(b[i], name));
    }
    lemma_same_way(b, a);
}

/// The same one way.
proof fn lemma_same_way(a: Seq<Columns>, b: Seq<Columns>)
    requires
        a.len() == b.len(),
        forall|i: int, name: Text|
            0 <= i < a.len() ==> #[trigger] may_have(a[i], name) == may_have(b[i], name)
                && part_type(a[i], name) == part_type(b[i], name),
    ensures
        forall|name: Text| #[trigger] two_types(a, name) ==> two_types(b, name),
        forall|name: Text| #[trigger] type_unsaid(a, name) ==> type_unsaid(b, name),
        forall|name: Text, ty: Ty| #[trigger] all_typed(a, name, ty) ==> all_typed(b, name, ty),
{
    assert forall|name: Text| #[trigger] two_types(a, name) implies two_types(b, name) by {
        let (i, j) = choose|i: int, j: int|
            {
                &&& 0 <= i < j < a.len()
                &&& may_have(#[trigger] a[i], name)
                &&& may_have(#[trigger] a[j], name)
                &&& !(part_type(a[i], name) is Unknown)
                &&& !(part_type(a[j], name) is Unknown)
                &&& part_type(a[i], name) != part_type(a[j], name)
            };
        assert(may_have(b[i], name) && may_have(b[j], name));
    }
    assert forall|name: Text| #[trigger] type_unsaid(a, name) implies type_unsaid(b, name) by {
        let (i, j) = choose|i: int, j: int|
            {
                &&& 0 <= i < j < a.len()
                &&& may_have(#[trigger] a[i], name)
                &&& may_have(#[trigger] a[j], name)
                &&& part_type(a[i], name) is Unknown || part_type(a[j], name) is Unknown
            };
        assert(may_have(b[i], name) && may_have(b[j], name));
    }
    assert forall|name: Text, ty: Ty| #[trigger] all_typed(a, name, ty) implies all_typed(
        b,
        name,
        ty,
    ) by {
        assert forall|i: int| 0 <= i < b.len() && may_have(#[trigger] b[i], name) implies part_type(
            b[i],
            name,
        ) == ty by {
            assert(may_have(a[i], name));
        }
    }
}

/// The columns of a `FROM` of indices, as the meaning has them and as the lowering has them.
proof fn lemma_source_same(of: Source, ecs: bool)
    requires
        super::sources_proof::says_ecs(of, ecs),
    ensures
        same_part(
            from_columns(metadata_of(of.metadata@), ecs),
            source_columns(metadata_of(of.indices@), metadata_of(of.metadata@)),
        ),
{
    assert(metadata_of(of.indices@).len() == of.indices@.len());
}

/// The table of the indices of a `FROM`, as it is meant, with its rows in the order that the plan
/// gives them.
proof fn lemma_main_meant(t: Told, of: Source, ecs: bool, got: Flow) -> (rows: Table)
    requires
        of.indices@.len() > 0,
        reads_well(t, of, ecs),
        got.cols == from_columns(metadata_of(of.metadata@), ecs),
        turned(Seq::empty(), from_may(t, of))(got),
    ensures
        indexed(t, metadata_of(of.indices@), metadata_of(of.metadata@), rows),
        same_rows(
            source_columns(metadata_of(of.indices@), metadata_of(of.metadata@)),
            rows,
            got.cols,
            got.rows,
        ),
{
    let n = got.rows.len();
    let found = Seq::new(n, |i: int| i);
    assert(allowed(Seq::empty(), got.rows, found));
    let last = Flow { rows: in_turn(got.rows, found), ..got };
    let meant = choose|meant: Flow| #[trigger]
        from_command(t, of, Seq::empty(), meant) && stands_for(meant, last);
    lemma_from_columns(of, ecs);
    assert forall|k: int| 0 <= k < n implies (#[trigger] meant.rows[k]).behind == got.rows[k].behind
        && forall|name: Text|
        may_have(got.cols, name) ==> #[trigger] cell(meant.cols, meant.rows[k].row, name) == cell(
            got.cols,
            got.rows[k].row,
            name,
        ) by {
        assert(last.rows[k].row == unsorted(got.rows[k].row));
        assert(row_stands(meant.cols, meant.rows[k].row, last.cols, last.rows[k].row));
        assert forall|name: Text| may_have(got.cols, name) implies #[trigger] cell(
            meant.cols,
            meant.rows[k].row,
            name,
        ) == cell(got.cols, got.rows[k].row, name) by {
            assert(known_to(last.cols, name));
            assert(seen(meant.cols, meant.rows[k].row, name) == seen(
                last.cols,
                last.rows[k].row,
                name,
            ));
            lemma_stored_kinds(got.cols, name);
            lemma_unsorted_at(got.rows[k].row, stored(got.cols, name));
        }
    }
    meant.rows
}

/// The rows of a table without the columns of a sort.
spec fn each_unsorted(rows: Table) -> Table {
    rows.map_values(|t: Tuple| of_events(t, unsorted(t.row)))
}

/// The same of some tables, together as one by one.
proof fn lemma_flat_unsorted(tables: Seq<Table>)
    ensures
        tables.map_values(|t: Table| each_unsorted(t)).flatten() == each_unsorted(tables.flatten()),
    decreases tables.len(),
{
    let f = |t: Table| each_unsorted(t);
    let all = tables.map_values(f);
    if tables.len() > 0 {
        let rest = tables.drop_first();
        lemma_flat_unsorted(rest);
        assert(all.drop_first() =~= rest.map_values(f));
        assert(all[0] == each_unsorted(tables[0]));
        assert(all.flatten() == all[0] + all.drop_first().flatten());
        assert(tables.flatten() == tables[0] + rest.flatten());
        assert(each_unsorted(tables[0] + rest.flatten()) =~= each_unsorted(tables[0])
            + each_unsorted(rest.flatten()));
    } else {
        assert(all.flatten() =~= Seq::empty());
        assert(each_unsorted(tables.flatten()) =~= Seq::empty());
    }
}

/// A part's rows where the union has its columns, of the table that the meaning has.
proof fn lemma_united_meant(
    meant: Flow,
    sub: Flow,
    cols: Columns,
    names: Set<Text>,
    rows: Table,
)
    requires
        apart(cols),
        same_part(sub.cols, meant.cols),
        same_rows(meant.cols, meant.rows, sub.cols, sub.rows),
        table_united(sub, cols, names, rows),
    ensures
        table_united(meant, cols, names, each_unsorted(rows)),
{
    let out = each_unsorted(rows);
    assert forall|k: int| 0 <= k < out.len() implies (#[trigger] out[k]).behind
        == meant.rows[k].behind && row_united(
        meant.cols,
        meant.rows[k].row,
        cols,
        names,
        out[k].row,
    ) by {
        assert(rows[k].behind == sub.rows[k].behind);
        assert(row_united(sub.cols, sub.rows[k].row, cols, names, rows[k].row));
        assert(meant.rows[k].behind == sub.rows[k].behind);
        assert forall|name: Text| #[trigger]
            cell(cols, out[k].row, name) == if may_have(meant.cols, name) && !names.contains(name) {
                cell(meant.cols, meant.rows[k].row, name)
            } else {
                Value::Missing
            } by {
            lemma_stored_kinds(cols, name);
            lemma_unsorted_at(rows[k].row, stored(cols, name));
            assert(cell(cols, rows[k].row, name) == cell(cols, out[k].row, name));
            assert(is_named(sub.cols, name) == is_named(meant.cols, name));
            assert(may_have(sub.cols, name) == may_have(meant.cols, name));
        }
    }
}

/// **A `FROM` with subqueries.** Of tables that its parts may give, the plan gives what
/// [`from_command`] says.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_joined_meant(
    t: Told,
    of: Source,
    ecs: bool,
    parts: Seq<Part>,
    come: (Seq<Flow>, Set<Text>, Seq<Table>),
    found: Seq<int>,
    got: Flow,
)
    requires
        of.indices@.len() > 0 ==> {
            &&& reads_well(t, of, ecs)
            &&& parts[0].may == turned(Seq::empty(), from_may(t, of))
            &&& parts[0].cols == from_columns(metadata_of(of.metadata@), ecs)
        },
        of.subqueries@.len() > 0,
        parts.len() == of.subqueries@.len() + super::several_proof::count_main(of),
        unites(cols_in(parts), true, got.cols),
        got.series == of.is_series,
        come_united(parts, got.cols, come.0, come.1, come.2),
        apart(got.cols),
        put_so(come.2, found, got.rows),
    ensures
        from_command(t, of, come.0.skip(super::several_proof::count_main(of)), got),
        looks_like(got, got),
{
    hide(unites);
    hide(nulled);
    hide(same_part);
    hide(same_rows);
    hide(table_united);
    let cols = got.cols;
    let (subs, names, tables) = come;
    let main = super::several_proof::count_main(of);
    let rest = subs.skip(main);
    let (indices, metadata) = (metadata_of(of.indices@), metadata_of(of.metadata@));
    let of_main = source_columns(indices, metadata);
    assert(rest.len() == of.subqueries@.len());
    let (rows, meant) = if main == 1 {
        assert((parts[0].may)(subs[0]));
        let rows = lemma_main_meant(t, of, ecs, subs[0]);
        lemma_source_same(of, ecs);
        (rows, seq![Flow { cols: of_main, rows, series: false }] + rest)
    } else {
        (lemma_indexed_some(t, indices, metadata), rest)
    };
    let shape = meant.map_values(|p: Flow| p.cols);
    assert forall|i: int| 0 <= i < subs.len() implies same_part(
        (#[trigger] subs[i]).cols,
        meant[i].cols,
    ) && same_rows(meant[i].cols, meant[i].rows, subs[i].cols, subs[i].rows) by {
        if i >= main {
            assert(meant[i] == subs[i]);
            reveal(same_part);
            reveal(same_rows);
        }
    }
    assert forall|i: int| 0 <= i < shape.len() implies same_part(
        #[trigger] cols_in(parts)[i],
        shape[i],
    ) by {
        assert(same_part(subs[i].cols, meant[i].cols));
    }
    lemma_same_unites(cols_in(parts), shape, cols, names);
    let plain = |t: Table| each_unsorted(t);
    let given = tables.map_values(plain);
    assert forall|i: int| 0 <= i < meant.len() implies table_united(
        meant[i],
        cols,
        names,
        #[trigger] given[i],
    ) by {
        assert(table_united(subs[i], cols, names, tables[i]));
        assert(same_part(subs[i].cols, meant[i].cols));
        lemma_united_meant(meant[i], subs[i], cols, names, tables[i]);
    }
    assert(all_united(meant, cols, names, given));
    lemma_flat_unsorted(tables);
    let (whole, had) = (given.flatten(), tables.flatten());
    crate::told::lemma_is_order(found, had.len());
    assert forall|i: int| 0 <= i < found.len() implies 0 <= #[trigger] found[i] < whole.len() by {
        assert(found.contains(found[i]));
    }
    assert(picks(whole, got.rows, found));
    assert(rearranged(whole, got.rows));
    assert(from_union(meant, got));
    assert(indexed(t, indices, metadata, rows));
    assert(of.indices@.map_values(|s: String| s@) == indices);
    assert(of.metadata@.map_values(|s: String| s@) == metadata);
    assert(indices.len() == of.indices@.len());
    assert forall|k: int| 0 <= k < got.rows.len() implies row_stands(
        cols,
        (#[trigger] got.rows[k]).row,
        cols,
        got.rows[k].row,
    ) by {
        let i = found[k];
        assert(tidy_row(cols, had[i].row));
        assert(got.rows[k].row == unsorted(had[i].row));
        assert forall|name: Text| !#[trigger] known_to(cols, name) implies value_at(
            got.rows[k].row,
            doubled(name),
        ) is Missing by {
            lemma_stored_kinds(cols, name);
            lemma_unsorted_at(had[i].row, doubled(name));
            assert(no_other(cols, had[i].row));
        }
    }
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

} // verus!
