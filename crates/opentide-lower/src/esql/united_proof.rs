//! What a `union` of several parts gives: the rows of each, one part after the other, where
//! the parts know the columns alike.
//!
//! [`Lower::united`](super::expr::Lower::united) puts every column of the parts under one
//! name. Where the parts are [`of_one_shape`], each column is already there, and the rows
//! are left as they are. Of parts that know a column differently (two types, two names in
//! the module, or a column that one of them has not) nothing is said here: see
//! [`union_columns`] for what the meaning makes of them.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::canonical::{get, member};
use opentide_semantics::env::{Scope, Table, Tuple};
use opentide_semantics::json::Json;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, own, value_at};
use vstd::prelude::*;

use super::columns_proof::{
    apart, known_to, lemma_stored_kinds, no_other, row_stands, stands_for, tidy, tidy_row,
};
use super::fits::{named_type, said_single, singles_hold};
use super::meaning::{Columns, stored};
use super::sorted_proof::is_own;
use super::staged::{How, gives, gives_so, is_read, singles};
use super::stages::{
    Flow, all_rows, asked, elsewhere, emptied, from_union, nulled, nulled_columns, part_type,
    rearranged, two_types, union_columns,
};
use super::value::doubled;
use crate::form::{Plan, Value as _};
use crate::made::nodes::{is_node, lemma_union_says};
use crate::made::{each, lemma_under, says_plan};
use crate::told::windows::{input_table, input_tables, lemma_union_tells};

verus! {

/// Whether a part has a column of a name that its text says.
pub(super) open spec fn has(cols: Columns, name: Text) -> bool {
    cols.known.contains_key(name) || cols.clock && name == "@timestamp"@
}

/// Whether two parts know a column alike: whether they have it, where the module has it, of
/// which type, and whether it may hold a list.
pub(super) open spec fn alike_at(a: Columns, b: Columns, name: Text) -> bool {
    &&& has(a, name) == has(b, name)
    &&& stored(a, name) == stored(b, name)
    &&& named_type(a, name) == named_type(b, name)
    &&& said_single(a, name) == said_single(b, name)
}

/// The same of every column.
pub(super) open spec fn alike(a: Columns, b: Columns) -> bool {
    &&& a.open == b.open
    &&& a.ecs == b.ecs
    &&& forall|name: Text| #[trigger] has(a, name) == has(b, name)
    &&& forall|name: Text| #[trigger] stored(a, name) == stored(b, name)
    &&& forall|name: Text| #[trigger] named_type(a, name) == named_type(b, name)
    &&& forall|name: Text| #[trigger] said_single(a, name) == said_single(b, name)
}

/// Whether there are parts, and all know their columns alike.
pub(super) open spec fn of_one_shape(cols: Seq<Columns>) -> bool {
    cols.len() > 0 && forall|i: int| 0 <= i < cols.len() ==> alike(#[trigger] cols[i], cols[0])
}

/// The columns of a union of parts of one shape are those of each part.
pub(super) proof fn lemma_union_alike(cols: Seq<Columns>)
    requires
        of_one_shape(cols),
    ensures
        alike(union_columns(cols), cols[0]),
    decreases cols.len(),
{
    let (next, most) = (cols.last(), cols.drop_last());
    assert(next == cols[cols.len() - 1]);
    let u = union_columns(cols);
    reveal_with_fuel(union_columns, 2);
    if cols.len() == 1 {
        assert(most.len() == 0);
        assert(u.known =~= next.known);
        assert(u == next);
    } else {
        assert forall|i: int| 0 <= i < most.len() implies alike(#[trigger] most[i], most[0]) by {
            assert(most[i] == cols[i]);
        }
        lemma_union_alike(most);
        let before = union_columns(most);
        let first = cols[0];
        assert(alike(before, first) && alike(next, first));
        assert(u.known == next.known.union_prefer_right(before.known));
        assert forall|name: Text| alike_at(u, first, name) by {
            assert(has(before, name) == has(first, name));
            assert(has(next, name) == has(first, name));
            assert(stored(before, name) == stored(first, name));
            assert(stored(next, name) == stored(first, name));
            assert(named_type(before, name) == named_type(first, name));
            assert(named_type(next, name) == named_type(first, name));
            assert(said_single(before, name) == said_single(first, name));
            assert(said_single(next, name) == said_single(first, name));
        }
        assert forall|name: Text| #[trigger] has(u, name) == has(first, name) by {
            assert(alike_at(u, first, name));
        }
        assert forall|name: Text| #[trigger] stored(u, name) == stored(first, name) by {
            assert(alike_at(u, first, name));
        }
        assert forall|name: Text| #[trigger] named_type(u, name) == named_type(first, name) by {
            assert(alike_at(u, first, name));
        }
        assert forall|name: Text| #[trigger] said_single(u, name) == said_single(first, name) by {
            assert(alike_at(u, first, name));
        }
    }
}

/// A filter that everything passes changes nothing.
proof fn lemma_all_stay(of: Record, stays: spec_fn((Text, Value)) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> stays(#[trigger] of[i]),
    ensures
        of.filter(stays) == of,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let before = of.drop_last();
        assert forall|i: int| 0 <= i < before.len() implies stays(#[trigger] before[i]) by {
            assert(before[i] == of[i]);
        }
        lemma_all_stay(before, stays);
        assert(before.push(of.last()) =~= of);
    }
}

/// Parts that know a column alike give it one type, so a union of them has the rows of each
/// as they are: that is what [`from_union`] says of them.
pub(super) proof fn lemma_one_type(parts: Seq<Flow>, rows: Table)
    requires
        of_one_shape(parts.map_values(|p: Flow| p.cols)),
        rearranged(all_rows(parts), rows),
    ensures
        ({
            let cols = union_columns(parts.map_values(|p: Flow| p.cols));
            from_union(parts, Flow { cols, rows, series: false })
        }),
{
    let cols = parts.map_values(|p: Flow| p.cols);
    let names = Set::<Text>::empty();
    assert forall|name: Text| !(#[trigger] two_types(cols, name)) by {
        assert forall|i: int| 0 <= i < cols.len() implies part_type(#[trigger] cols[i], name)
            == part_type(cols[0], name) by {
            assert(alike(cols[i], cols[0]));
            assert(named_type(cols[i], name) == named_type(cols[0], name));
        }
    }
    assert(nulled(cols, names));
    let u = union_columns(cols);
    assert(nulled_columns(u, names).known =~= u.known);
    assert(nulled_columns(u, names) == u);
    let same = parts.map_values(|p: Flow| emptied(p, names));
    assert forall|i: int| 0 <= i < parts.len() implies #[trigger] same[i] == parts[i] by {
        let rows = emptied(parts[i], names).rows;
        assert forall|k: int| 0 <= k < rows.len() implies #[trigger] rows[k]
            == parts[i].rows[k] by {
            lemma_all_stay(parts[i].rows[k].row, elsewhere(parts[i].cols, names));
        }
        assert(rows =~= parts[i].rows);
    }
    assert(same =~= parts);
}

/// A row that is tidy to a part, and whose columns hold what the part says, is so to one
/// that knows them alike.
pub(super) proof fn lemma_row_alike(h: How, a: Columns, b: Columns, t: Tuple)
    requires
        alike(a, b),
    ensures
        tidy_row(a, t.row) == tidy_row(b, t.row),
        singles_hold(asked(h.t, a, t.row)) == singles_hold(asked(h.t, b, t.row)),
{
    assert forall|name: Text| known_to(a, name) == #[trigger] known_to(b, name) by {
        assert(has(a, name) == has(b, name));
    }
    assert(no_other(a, t.row) == no_other(b, t.row));
    let (x, y) = (asked(h.t, a, t.row), asked(h.t, b, t.row));
    assert forall|name: Text| #[trigger]
        super::meaning::read(x, name) == super::meaning::read(y, name) by {
        assert(stored(a, name) == stored(b, name));
    }
    if singles_hold(x) {
        lemma_singles_alike(h, a, b, t);
    }
    if singles_hold(y) {
        assert forall|name: Text| #[trigger] stored(b, name) == stored(a, name) by {
            assert(stored(a, name) == stored(b, name));
        }
        assert forall|name: Text| #[trigger] said_single(b, name) == said_single(a, name) by {
            assert(said_single(a, name) == said_single(b, name));
        }
        lemma_singles_alike(h, b, a, t);
    }
}

/// What one part says of its lists holds as another says it.
proof fn lemma_singles_alike(h: How, a: Columns, b: Columns, t: Tuple)
    requires
        forall|name: Text| #[trigger] stored(a, name) == stored(b, name),
        forall|name: Text| #[trigger] said_single(a, name) == said_single(b, name),
        singles_hold(asked(h.t, a, t.row)),
    ensures
        singles_hold(asked(h.t, b, t.row)),
{
    let (x, y) = (asked(h.t, a, t.row), asked(h.t, b, t.row));
    assert forall|name: Text| said_single(y.cols, name) implies !(#[trigger] super::meaning::read(
        y,
        name,
    ) is List) by {
        assert(said_single(a, name) == said_single(b, name));
        assert(stored(a, name) == stored(b, name));
        assert(!(super::meaning::read(x, name) is List));
    }
}

/// What a table gives under the columns of a part, it gives under columns known alike.
pub(super) open spec fn told_as(a: Columns, may: spec_fn(Flow) -> bool) -> spec_fn(Flow) -> bool {
    |f: Flow| may(Flow { cols: a, ..f })
}

/// One part alone.
pub(super) proof fn lemma_gives_alike(
    j: Json,
    h: How,
    a: Columns,
    b: Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        alike(a, b),
        gives(j, h, a, series, may),
    ensures
        gives(j, h, b, series, told_as(a, may)),
{
    reveal(gives);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(j, p) && is_read(h, w) implies #[trigger] gives_so(
        p,
        h,
        w,
        at,
        b,
        series,
        told_as(a, may),
    ) by {
        assert(gives_so(p, h, w, at, a, series, may));
        let rows = table(w, p, at)->Ok_0;
        assert forall|k: int| 0 <= k < rows.len() implies singles_hold(
            asked(h.t, b, (#[trigger] rows[k]).row),
        ) by {
            lemma_row_alike(h, a, b, rows[k]);
        }
    }
}

/// A `union` of some plans, also of one, is read as their rows together.
proof fn lemma_union_read(j: Json, parts: Seq<Plan>, p: means::Plan)
    requires
        says_plan(j, p),
        is_node(j, "union"@, seq![("inputs"@, each(parts))]),
    ensures
        p matches means::Plan::Union { inputs, tag } && tag is None && inputs.len() == parts.len()
            && forall|i: int|
            0 <= i < parts.len() ==> says_plan(parts[i].formal(), #[trigger] inputs[i]),
{
    reveal_strlit("node");
    reveal_strlit("inputs");
    reveal_strlit("tag");
    let all = seq![("node"@, Json::Str("union"@))] + seq![("inputs"@, each(parts))];
    lemma_under(all, "node"@, 0);
    lemma_under(all, "inputs"@, 1);
    lemma_under(all, "tag"@, -1);
    assert(get(j, "node"@) == member(all, "node"@));
    assert(get(j, "inputs"@) == member(all, "inputs"@));
    assert(get(j, "tag"@) == member(all, "tag"@));
    lemma_union_says(j, p);
    let inputs = p->Union_inputs;
    let written = each(parts)->List_0;
    assert forall|i: int| 0 <= i < parts.len() implies says_plan(
        parts[i].formal(),
        #[trigger] inputs[i],
    ) by {
        assert(written[i] == parts[i].formal());
    }
}

/// A tidy part alone.
pub(super) proof fn lemma_tidy_alike(j: Json, h: How, a: Columns, b: Columns)
    requires
        alike(a, b),
        tidy(j, h, a),
    ensures
        tidy(j, h, b),
{
    reveal(tidy);
    lemma_apart_alike(a, b);
    assert forall|t: Tuple| #[trigger] tidy_row(a, t.row) implies tidy_row(b, t.row) by {
        lemma_row_alike(h, a, b, t);
    }
    assert forall|p: means::Plan, w: World, at: Scope|
        #![trigger table(w, p, at)]
        says_plan(j, p) && is_read(h, w) implies (table(w, p, at) matches Ok(rows) ==> forall|
        i: int,
    |
        0 <= i < rows.len() ==> tidy_row(b, (#[trigger] rows[i]).row)) by {
        if let Ok(rows) = table(w, p, at) {
            assert forall|i: int| 0 <= i < rows.len() implies tidy_row(
                b,
                (#[trigger] rows[i]).row,
            ) by {
                assert(tidy_row(a, rows[i].row));
                lemma_row_alike(h, a, b, rows[i]);
            }
        }
    }
}

/// What a part of a union gives.
pub(super) ghost struct Part {
    /// Its columns.
    pub cols: Columns,
    /// Whether its rows are those of a `TS`.
    pub series: bool,
    /// The tables it may give.
    pub may: spec_fn(Flow) -> bool,
}

/// The columns of some parts.
pub(super) open spec fn cols_in(parts: Seq<Part>) -> Seq<Columns> {
    parts.map_values(|p: Part| p.cols)
}

/// Whether these are tables that the parts may give, one of each.
pub(super) open spec fn one_of_each(parts: Seq<Part>, subs: Seq<Flow>) -> bool {
    subs.len() == parts.len() && forall|i: int|
        0 <= i < parts.len() ==> (parts[i].may)(#[trigger] subs[i]) && subs[i].cols == parts[i].cols
            && subs[i].series == parts[i].series
}

/// A table with the rows of each part, one part after the other.
pub(super) open spec fn rows_of_each(parts: Seq<Part>) -> spec_fn(Flow) -> bool {
    |f: Flow|
        exists|subs: Seq<Flow>| #[trigger] one_of_each(parts, subs) && f.rows == all_rows(subs)
}

/// What holds of every row of some tables holds of their rows together.
proof fn lemma_flat_holds(tables: Seq<Table>, ok: spec_fn(Tuple) -> bool)
    requires
        forall|i: int, k: int|
            0 <= i < tables.len() && 0 <= k < tables[i].len() ==> ok(#[trigger] tables[i][k]),
    ensures
        forall|k: int| 0 <= k < tables.flatten().len() ==> ok(#[trigger] tables.flatten()[k]),
    decreases tables.len(),
{
    if tables.len() > 0 {
        let rest = tables.drop_first();
        assert forall|i: int, k: int| 0 <= i < rest.len() && 0 <= k < rest[i].len() implies ok(
            #[trigger] rest[i][k],
        ) by {
            assert(rest[i] == tables[i + 1]);
            assert(ok(tables[i + 1][k]));
        }
        lemma_flat_holds(rest, ok);
        let (first, more) = (tables[0], rest.flatten());
        assert(tables.flatten() == first + more);
        assert forall|k: int| 0 <= k < (first + more).len() implies ok(
            #[trigger] (first + more)[k],
        ) by {
            if k < first.len() {
                assert(ok(tables[0][k]));
            } else {
                assert((first + more)[k] == more[k - first.len()]);
            }
        }
    }
}

/// A union gives the rows of its parts, one part after the other, and is tidy where each
/// part is.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_gives_union(
    r: Json,
    plans: Seq<Plan>,
    h: How,
    parts: Seq<Part>,
    cols: Columns,
    series: bool,
)
    requires
        is_node(r, "union"@, seq![("inputs"@, each(plans))]),
        plans.len() == parts.len(),
        parts.len() > 0,
        forall|i: int|
            0 <= i < parts.len() ==> alike((#[trigger] parts[i]).cols, cols) && gives(
                plans[i].formal(),
                h,
                parts[i].cols,
                parts[i].series,
                parts[i].may,
            ),
    ensures
        gives(r, h, cols, series, rows_of_each(parts)),
        (forall|i: int|
            0 <= i < parts.len() ==> tidy(plans[i].formal(), h, (#[trigger] parts[i]).cols))
            ==> tidy(r, h, cols),
{
    hide(tidy_row);
    hide(singles_hold);
    hide(alike);
    reveal(gives);
    let all_tidy = forall|i: int|
        0 <= i < parts.len() ==> tidy(plans[i].formal(), h, (#[trigger] parts[i]).cols);
    assert forall|p: means::Plan, w: World, at: Scope|
        #![trigger table(w, p, at)]
        says_plan(r, p) && is_read(h, w) implies {
        &&& gives_so(p, h, w, at, cols, series, rows_of_each(parts))
        &&& all_tidy ==> forall|k: int|
            0 <= k < table(w, p, at)->Ok_0.len() ==> tidy_row(
                cols,
                (#[trigger] table(w, p, at)->Ok_0[k]).row,
            )
    } by {
        lemma_union_read(r, plans, p);
        lemma_union_tells(w, p, at);
        let inputs = p->Union_inputs;
        let tables = input_tables(w, inputs, at);
        let subs = Seq::new(
            parts.len(),
            |i: int| Flow { cols: parts[i].cols, rows: tables[i], series: parts[i].series },
        );
        assert forall|i: int| 0 <= i < inputs.len() implies {
            &&& (#[trigger] input_table(w, inputs, at, i)) is Ok
            &&& (parts[i].may)(subs[i])
            &&& singles(h.t, parts[i].cols, tables[i])
        } by {
            assert(says_plan(plans[i].formal(), inputs[i]));
            assert(alike(parts[i].cols, cols));
            assert(gives_so(
                inputs[i],
                h,
                w,
                at.part(i as nat),
                parts[i].cols,
                parts[i].series,
                parts[i].may,
            ));
        }
        assert forall|i: int| 0 <= i < parts.len() implies (parts[i].may)(#[trigger] subs[i]) by {
            assert(input_table(w, inputs, at, i) is Ok);
        }
        assert(one_of_each(parts, subs));
        assert(subs.map_values(|f: Flow| f.rows) =~= tables);
        let single = |t: Tuple| singles_hold(asked(h.t, cols, t.row));
        assert forall|i: int, k: int|
            0 <= i < tables.len() && 0 <= k < tables[i].len() implies single(
            #[trigger] tables[i][k],
        ) by {
            assert(input_table(w, inputs, at, i) is Ok);
            assert(alike(parts[i].cols, cols));
            lemma_row_alike(h, parts[i].cols, cols, tables[i][k]);
        }
        lemma_flat_holds(tables, single);
        let rows = tables.flatten();
        assert forall|k: int| 0 <= k < rows.len() implies singles_hold(
            asked(h.t, cols, (#[trigger] rows[k]).row),
        ) by {
            assert(single(rows[k]));
        }
        if all_tidy {
            let neat = |t: Tuple| tidy_row(cols, t.row);
            assert forall|i: int, k: int|
                0 <= i < tables.len() && 0 <= k < tables[i].len() implies neat(
                #[trigger] tables[i][k],
            ) by {
                assert(input_table(w, inputs, at, i) is Ok);
                assert(tidy(plans[i].formal(), h, parts[i].cols));
                assert(alike(parts[i].cols, cols));
                reveal(tidy);
                assert(says_plan(plans[i].formal(), inputs[i]));
                assert(table(w, inputs[i], at.part(i as nat)) == Ok::<
                    Table,
                    opentide_semantics::env::Stop,
                >(tables[i]));
                lemma_row_alike(h, parts[i].cols, cols, tables[i][k]);
            }
            lemma_flat_holds(tables, neat);
            assert forall|k: int| 0 <= k < rows.len() implies tidy_row(
                cols,
                (#[trigger] rows[k]).row,
            ) by {
                assert(neat(rows[k]));
            }
        }
    }
    if all_tidy {
        reveal(tidy);
        assert(alike(parts[0].cols, cols));
        assert(tidy(plans[0].formal(), h, parts[0].cols));
        lemma_apart_alike(parts[0].cols, cols);
    }
}

/// Names that are apart to a part are so to one that knows its columns alike.
pub(super) proof fn lemma_apart_alike(a: Columns, b: Columns)
    requires
        alike(a, b),
        apart(a),
    ensures
        apart(b),
{
    assert forall|name: Text| b.known.contains_key(name) implies (#[trigger] b.known[name]).stored
        == doubled(name) || own(b.known[name].stored) && !is_own(b.known[name].stored) by {
        assert(stored(a, name) == stored(b, name));
        assert(stored(b, name) == b.known[name].stored);
        lemma_stored_kinds(a, name);
    }
    assert forall|x: Text, y: Text| #[trigger] stored(b, x) == #[trigger] stored(b, y) implies x
        == y by {
        assert(stored(a, x) == stored(b, x) && stored(a, y) == stored(b, y));
    }
}

/// The rows of parts of one shape, one part after the other, stand for the union that the
/// meaning makes of them.
pub(super) proof fn lemma_union_stands(subs: Seq<Flow>, cols: Columns, series: bool)
    requires
        of_one_shape(subs.map_values(|f: Flow| f.cols)),
        alike(subs[0].cols, cols),
        forall|k: int|
            0 <= k < all_rows(subs).len() ==> tidy_row(cols, (#[trigger] all_rows(subs)[k]).row),
    ensures
        stands_for(
            Flow {
                cols: union_columns(subs.map_values(|f: Flow| f.cols)),
                rows: all_rows(subs),
                series,
            },
            Flow { cols, rows: all_rows(subs), series },
        ),
{
    let of = subs.map_values(|f: Flow| f.cols);
    lemma_union_alike(of);
    assert(of[0] == subs[0].cols);
    let u = union_columns(of);
    assert forall|name: Text| #[trigger] known_to(cols, name) implies named_type(u, name)
        == named_type(cols, name) && said_single(u, name) == said_single(cols, name) by {
        assert(named_type(u, name) == named_type(of[0], name));
        assert(said_single(u, name) == said_single(of[0], name));
    }
    assert forall|name: Text| #[trigger] known_to(u, name) implies known_to(cols, name) by {
        assert(has(u, name) == has(of[0], name));
        assert(has(of[0], name) == has(cols, name));
    }
    let rows = all_rows(subs);
    assert forall|k: int| 0 <= k < rows.len() implies row_stands(
        u,
        (#[trigger] rows[k]).row,
        cols,
        rows[k].row,
    ) by {
        assert(tidy_row(cols, rows[k].row));
        assert forall|name: Text| #[trigger]
            known_to(cols, name) && super::columns_proof::seen(u, rows[k].row, name)
                == super::columns_proof::seen(cols, rows[k].row, name) || !known_to(cols, name)
                && value_at(rows[k].row, doubled(name)) is Missing by {
            assert(stored(u, name) == stored(of[0], name));
            assert(stored(of[0], name) == stored(cols, name));
        }
    }
}

} // verus!
