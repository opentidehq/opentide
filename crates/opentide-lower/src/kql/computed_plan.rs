//! The plan that the lowering makes of an `mv-expand` of computed lists (#5243): a `map` that
//! sets each list in a column of its own, the nodes of the stage over those columns, and a
//! `map` without them. It gives what [`super::computed`] says that KQL's meaning allows.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope, Site, Stop, Table as Tuples, each_row};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table, term};
use opentide_semantics::module as means_as;
use opentide_semantics::value::{Record, Text, Value, over};
use vstd::prelude::*;

use super::Kql;
use super::abreast::{all_without, lemma_drop_here};
use super::computed::{
    all_hidden, are_computed, as_list, covers_computed, fitting, hidden_cells, hidden_columns,
    hides_as, is_computed, lemma_as_list, lemma_computed, lemma_computed_fits, list_value,
    listed_at, listed_so, listed_table, lists_come, may_keep, reads_hidden, values_covered,
    with_lists,
};
use super::extended::{bared, lemma_bare_each, lemma_set_fits, lemma_stays};
use super::frame::{asked, covered, goes_on, had_room, known, means_term, walks_terms};
use super::meaning::tables::expanded::{expanded, list_name, listed_columns, placed};
use super::meaning::tables::on_row;
use super::meaning::tables::rows::{picks, row_by_row, set_column, then};
use super::meaning::values::asks;
use super::meaning::{Asked, Tabled, found};
use super::scalar::Row;
use super::sourced::lemma_map_read;
use super::spread::{
    asked_as, covers_expand, held_table, is_spread_plan, lemma_spread_plan, name_of, spread_columns,
};
use super::staged::{
    after_stage, all_fit, at_work, bare, bare_rows, carries, covers_stage, fits_row, gives,
    gives_so, lemma_fits, runs, sees, stands, stood, walks_stage,
};
use super::tree::{Does, Expand, Expr, Gives, Stage};
use super::types::{Table, Type};
use crate::cql::flow::maps::lemma_drops;
use crate::esql::value::doubled;
use crate::form::{Term, Value as _};
use crate::made::nodes::is_node;
use crate::made::{each, each_pair, says_plan, says_term};
use crate::told::alike;
use crate::told::outcomes;
use crate::told::outcomes::{comes, worth_any};
use crate::told::rows::{lemma_map_each, mapped, set_fates, set_on};

#[cfg(verus_keep_ghost)]
use super::frame::goes_with;
#[cfg(verus_keep_ghost)]
use super::meaning::tables::unbound;
verus! {

// ------------------------------------------------------------------ what the lowering makes
/// The values of the lists, in their order.
pub(in crate::kql) open spec fn computed_values(x: Expand) -> Seq<Expr> {
    Seq::new(x.lists@.len(), |k: int| list_value(x, k))
}

/// Whether these set the first `n` lists, each in its column, to the terms made of them.
pub(in crate::kql) open spec fn sets_lists(
    set: Seq<(String, Term)>,
    x: Expand,
    made: Seq<(Term, Type)>,
    n: nat,
) -> bool {
    &&& set.len() == n
    &&& made.len() == n
    &&& forall|k: int|
        0 <= k < n ==> (#[trigger] set[k]).0@ == hides_as(x, k) && set[k].1 == made[k].0
}

/// Whether a table is another after the stage, with these plans between the two.
pub(in crate::kql) open spec fn is_listed(
    from: Table,
    to: Table,
    x: Expand,
    y: Expand,
    set: Seq<(String, Term)>,
    gone: Seq<String>,
    first: formal::Json,
    second: formal::Json,
    rows: crate::profile::RowsSay,
) -> bool {
    &&& is_node(first, "map"@, seq![("input"@, from.plan.formal()), ("set"@, each_pair(set))])
    &&& is_spread_plan(first, second, y, rows)
    &&& is_node(
        to.plan.formal(),
        "map"@,
        seq![("input"@, second), ("set"@, each_pair(Seq::empty())), ("drop"@, each(gone))],
    )
    &&& gone.map_values(|n: String| n@) == all_hidden(x)
    &&& known(to.columns@) == match y.index {
        Some(index) => set_column(
            spread_columns(known(from.columns@), y, y.lists@.len()),
            index@,
            Type::Long,
        ),
        None => spread_columns(known(from.columns@), y, y.lists@.len()),
    }
    &&& to.open == from.open
    &&& to.order@.len() == 0
    &&& to.copies.keeps_none()
    &&& to.split == from.split
}

// ------------------------------------------------------------------ the lists in their columns
/// A row fits with the first `k` lists set.
proof fn lemma_hidden_fits(q: Asked, t: Tabled, x: Expand, row: Record, values: Seq<Value>, k: nat)
    requires
        fits_row(q, t, row),
        t.stored == Map::<Text, Text>::empty(),
        k <= x.lists@.len(),
    ensures
        fits_row(
            q,
            Tabled { columns: hidden_columns(t.columns, x, k), ..t },
            over(row, hidden_cells(x, values).take(k as int)),
        ),
    decreases k,
{
    let set = hidden_cells(x, values).take(k as int);
    if k > 0 {
        let m = (k - 1) as nat;
        lemma_hidden_fits(q, t, x, row, values, m);
        assert(set.drop_last() =~= hidden_cells(x, values).take(m as int));
        assert(set.last() == (hides_as(x, m as int), values[m as int]));
        lemma_as_list(name_of(x.lists@[m as int].0), name_of(x.lists@[m as int].0));
        lemma_set_fits(
            q,
            Tabled { columns: hidden_columns(t.columns, x, m), ..t },
            Tabled { columns: hidden_columns(t.columns, x, k), ..t },
            over(row, set.drop_last()),
            hides_as(x, m as int),
            Type::Dyn,
            values[m as int],
        );
    } else {
        assert(set =~= Seq::empty());
    }
}

/// What a `map` that sets them gives of one row.
pub(in crate::kql) proof fn lemma_one_listed(
    q: Asked,
    t: Tabled,
    x: Expand,
    made: Seq<(Term, Type)>,
    w: World,
    sets: Seq<(Text, means_as::Term)>,
    keep: Option<means_as::Naming>,
    drop: means_as::Naming,
    rows: Tuples,
    i: int,
    here: Scope,
)
    requires
        t.stored == Map::<Text, Text>::empty(),
        0 <= i < rows.len(),
        fits_row(q, t, rows[i].row),
        keep is None,
        drop.names.len() == 0,
        drop.like.len() == 0,
        sets.len() == x.lists@.len(),
        made.len() == sets.len(),
        forall|k: int|
            0 <= k < sets.len() ==> (#[trigger] sets[k]).0 == hides_as(x, k) && says_term(
                made[k].0.formal(),
                sets[k].1,
            ),
        forall|k: int|
            0 <= k < made.len() ==> worth_any(
                w,
                (#[trigger] made[k]).0,
                here,
                super::meaning::value(on_row(q, t, rows[i].row), list_value(x, k)),
            ),
    ensures
        listed_so(q, t, x, rows[i].row, bared(mapped(w, sets, keep, drop, rows[i], here))),
        bared(mapped(w, sets, keep, drop, rows[i], here)) matches Ok(more) ==> forall|j: int|
            0 <= j < more.len() ==> fits_row(q, listed_table(q, t, x), #[trigger] more[j]),
{
    let n = x.lists@.len();
    let row = rows[i].row;
    let one = on_row(q, t, row);
    let vs = set_fates(w, sets, here);
    assert(lists_come(q, t, x, row, vs)) by {
        assert forall|k: int| 0 <= k < vs.len() implies super::meaning::value(
            one,
            list_value(x, k),
        )(#[trigger] vs[k]) by {
            assert(sets[k].0 == hides_as(x, k));
            let may = super::meaning::value(one, list_value(x, k));
            assert(worth_any(w, made[k].0, here, may));
            assert(comes(w, sets[k].1, here, may));
            reveal(comes);
            assert(alike(here.part(k as nat), here));
        }
    }
    let g = bared(mapped(w, sets, keep, drop, rows[i], here));
    if let Ok(values) = outcomes::in_order(vs) {
        let cells = hidden_cells(x, values);
        lemma_stays(row, keep, drop);
        lemma_hidden_fits(q, t, x, row, values, n);
        assert(cells.take(n as int) =~= cells);
        assert(Seq::new(sets.len(), |k: int| (sets[k].0, values[k])) =~= cells);
        assert(g->Ok_0 =~= seq![set_on(row, sets, keep, drop, values)]);
        assert(fits_row(q, listed_table(q, t, x), over(row, cells)));
    }
    assert(g == with_lists(x, row, vs));
}

/// What it gives of all rows, at one place.
pub(in crate::kql) proof fn lemma_listed_here(
    q: Asked,
    t: Tabled,
    x: Expand,
    made: Seq<(Term, Type)>,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        t.stored == Map::<Text, Text>::empty(),
        p matches means_as::Plan::Map { input, set, keep, drop } && {
            &&& gives_so(q, t, w, *input, at.part(0))
            &&& keep is None && drop.names.len() == 0 && drop.like.len() == 0
            &&& set.len() == x.lists@.len() && made.len() == set.len()
            &&& forall|k: int|
                0 <= k < set.len() ==> (#[trigger] set[k]).0 == hides_as(x, k) && says_term(
                    made[k].0.formal(),
                    set[k].1,
                )
            &&& table(w, *input, at.part(0)) matches Ok(rows) ==> forall|i: int, k: int|
                0 <= i < rows.len() && 0 <= k < made.len() ==> worth_any(
                    w,
                    (#[trigger] made[k]).0,
                    at.part(9).on(i as nat, (#[trigger] rows[i]).row),
                    super::meaning::value(on_row(q, t, rows[i].row), list_value(x, k)),
                )
        },
    ensures
        gives_so(q, listed_table(q, t, x), w, p, at),
{
    let u = listed_table(q, t, x);
    let all = |rows: Seq<Record>| row_by_row(rows.len(), listed_at(q, t, x, rows));
    assert(u.may == then(fitting(q, t), all));
    lemma_map_each(w, p, at);
    if let means_as::Plan::Map { input, set, keep, drop } = p {
        match table(w, *input, at.part(0)) {
            Err(stop) => {
                assert(fitting(q, t)(Err::<Seq<Record>, Stop>(stop)));
            },
            Ok(rows) => {
                let of = bare_rows(rows);
                let f = |i: int|
                    mapped(w, set, keep, drop, rows[i], at.part(9).on(i as nat, rows[i].row));
                let pick = |i: int| bared(f(i));
                let good = |row: Record| fits_row(q, u, row);
                let one = listed_at(q, t, x, of);
                assert forall|i: int| 0 <= i < rows.len() implies one(i, #[trigger] pick(i)) && (
                pick(i) matches Ok(more) ==> forall|j: int|
                    0 <= j < more.len() ==> good(#[trigger] more[j])) by {
                    let here = at.part(9).on(i as nat, rows[i].row);
                    assert(of[i] == rows[i].row);
                    assert(fits_row(q, t, of[i]));
                    lemma_one_listed(q, t, x, made, w, set, keep, drop, rows, i, here);
                }
                lemma_bare_each(rows.len(), f, pick, good);
                let g = each_row(of.len(), pick);
                assert(picks(of.len(), one, pick, g));
                assert(all(of)(g));
                assert(fitting(q, t)(Ok::<Seq<Record>, Stop>(of)));
                if let Ok(more) = g {
                    assert forall|j: int| 0 <= j < more.len() implies fits_row(
                        q,
                        u,
                        #[trigger] more[j],
                    ) by {
                        assert(good(more[j]));
                    }
                }
            },
        }
    }
}

// ------------------------------------------------------------------ the walk of the values
/// What the walk of the values promises at a row where they are covered.
proof fn lemma_values_mean(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    x: Expand,
    made: Seq<(Term, Type)>,
    q: Asked,
    t: Tabled,
    row: Record,
    w: World,
    here: Scope,
)
    requires
        walks_terms(k, row0, after, row1, computed_values(x), made),
        super::staged::reads_table(k, row0, q, t),
        fits_row(q, t, row),
        values_covered(q, t, x, row),
        asks(on_row(q, t, row), w, here),
    ensures
        goes_with(unbound(q), k, after),
        row1 == row0,
        had_room(k, after) && super::frame::plans_said(after.s.named(), w) ==> forall|n: int|
            0 <= n < made.len() ==> means_term(
                #[trigger] made[n],
                on_row(q, t, row),
                w,
                here,
                list_value(x, n),
            ),
{
    let one = on_row(q, t, row);
    let of = computed_values(x);
    lemma_fits(q, t, row);
    super::frame::lemma_given_here(k.given@, t.given, q, one.row, k.s.named());
    assert(asked(k, row0, one));
    assert forall|m: int| 0 <= m < of.len() implies covered(one, #[trigger] of[m]) by {
        assert(x.lists@[m] == x.lists@[m]);
        assert(of[m] == list_value(x, m));
    }
    if had_room(k, after) && super::frame::plans_said(after.s.named(), w) {
        assert(super::frame::ready(one, w, k, after));
        assert forall|n: int| 0 <= n < made.len() implies means_term(
            #[trigger] made[n],
            one,
            w,
            here,
            list_value(x, n),
        ) by {
            assert(of[n] == list_value(x, n));
        }
    }
}

/// The first `map` gives the table with its lists.
proof fn lemma_first(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    x: Expand,
    set: Seq<(String, Term)>,
    made: Seq<(Term, Type)>,
    j: formal::Json,
    r: formal::Json,
    q: Asked,
    t: Tabled,
)
    requires
        walks_terms(k, row0, after, row1, computed_values(x), made),
        super::staged::reads_table(k, row0, q, t),
        had_room(k, after),
        covers_computed(q, t, x),
        gives(j, k.s.named(), q, t),
        sets_lists(set, x, made, x.lists@.len()),
        is_node(r, "map"@, seq![("input"@, j), ("set"@, each_pair(set))]),
        super::frame::extends(k.s.named(), after.s.named()),
    ensures
        gives(r, after.s.named(), q, listed_table(q, t, x)),
{
    super::staged::lemma_more_named(j, k.s.named(), after.s.named(), q, t);
    reveal(gives);
    let named = after.s.named();
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(r, p) && runs(q, w, named) && stood(
            listed_table(q, t, x),
            at,
        ) implies #[trigger] gives_so(q, listed_table(q, t, x), w, p, at) by {
        super::frame::lemma_fewer_plans(k.s.named(), after.s.named(), w);
        lemma_map_read(r, j, set, p);
        if let means_as::Plan::Map { input, set: sets, keep, drop } = p {
            assert(gives_so(q, t, w, *input, at.part(0)));
            assert forall|i: int| 0 <= i < sets.len() implies (#[trigger] sets[i]).0 == hides_as(
                x,
                i,
            ) && says_term(made[i].0.formal(), sets[i].1) by {
                assert(set[i].0@ == hides_as(x, i) && set[i].1 == made[i].0);
            }
            if let Ok(rows) = table(w, *input, at.part(0)) {
                let all = bare_rows(rows);
                assert forall|i: int, n: int|
                    0 <= i < rows.len() && 0 <= n < made.len() implies worth_any(
                    w,
                    (#[trigger] made[n]).0,
                    at.part(9).on(i as nat, (#[trigger] rows[i]).row),
                    super::meaning::value(on_row(q, t, rows[i].row), list_value(x, n)),
                ) by {
                    let here = at.part(9).on(i as nat, rows[i].row);
                    assert(all[i] == rows[i].row);
                    assert(fits_row(q, t, all[i]));
                    assert(values_covered(q, t, x, all[i]));
                    assert(asks(on_row(q, t, all[i]), w, here));
                    lemma_values_mean(k, row0, after, row1, x, made, q, t, all[i], w, here);
                    assert(means_term(made[n], on_row(q, t, all[i]), w, here, list_value(x, n)));
                }
            }
            lemma_listed_here(q, t, x, made, w, p, at);
        }
    }
}

/// The last one gives what the stage does.
proof fn lemma_last(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    y: Expand,
    named: Seq<(Text, formal::Json)>,
    gone: Seq<String>,
    j: formal::Json,
    r: formal::Json,
)
    requires
        s.is == Does::Expand(x),
        placed(t, x, true) == x,
        covers_computed(q, t, x),
        t.stored == Map::<Text, Text>::empty(),
        reads_hidden(x, y),
        gives(j, named, q, held_table(q, listed_table(q, t, x), y)),
        gone.map_values(|n: String| n@) == all_hidden(x),
        is_node(
            r,
            "map"@,
            seq![("input"@, j), ("set"@, each_pair(Seq::empty())), ("drop"@, each(gone))],
        ),
    ensures
        gives(r, named, q, expanded(q, t, s)),
{
    reveal(gives);
    let held = held_table(q, listed_table(q, t, x), y);
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(r, p) && runs(q, w, named) && stood(
            expanded(q, t, s),
            at,
        ) implies #[trigger] gives_so(q, expanded(q, t, s), w, p, at) by {
        lemma_drops(r, j, gone, p);
        lemma_drop_here(w, p, at, all_hidden(x));
        let under = *p->Map_input;
        assert(gives_so(q, held, w, under, at.part(0)));
        match table(w, under, at.part(0)) {
            Ok(rows) => {
                lemma_computed(q, t, s, x, y, Ok(bare_rows(rows)));
                lemma_computed_fits(q, t, s, x, y, bare_rows(rows));
            },
            Err(stop) => {
                lemma_computed(q, t, s, x, y, Err(stop));
            },
        }
    }
}

// ------------------------------------------------------------------ the step of the walk
/// The columns are those that the meaning lists.
pub(in crate::kql) proof fn lemma_listed_columns(t: Tabled, x: Expand, y: Expand, k: nat)
    requires
        k <= x.lists@.len(),
        are_computed(t.columns, x),
        reads_hidden(x, y),
    ensures
        listed_columns(t, x, k) == spread_columns(t.columns, y, k),
    decreases k,
{
    if k > 0 {
        lemma_listed_columns(t, x, y, (k - 1) as nat);
        assert(is_computed(t.columns, x.lists@[k - 1]));
        assert(list_name(t, x.lists@[k - 1].0) == Some(name_of(x.lists@[k - 1].0)));
        assert(name_of(y.lists@[k - 1].0) == name_of(x.lists@[k - 1].0));
    }
}

/// What the lowering makes of such a stage is what it means.
pub(in crate::kql) proof fn lemma_computed_stage(
    k: Kql,
    from: Table,
    row0: Row,
    after: Kql,
    row1: Row,
    to: Table,
    s: Stage,
    x: Expand,
    y: Expand,
    set: Seq<(String, Term)>,
    made: Seq<(Term, Type)>,
    gone: Seq<String>,
    first: formal::Json,
    second: formal::Json,
)
    requires
        s.is matches Does::Expand(of) && of == x,
        forall|t: Tabled| t.columns == known(from.columns@) ==> #[trigger] placed(t, x, true) == x,
        are_computed(known(from.columns@), x),
        walks_terms(k, row0, after, row1, computed_values(x), made),
        row0.columns@ == from.columns@,
        row0.open == from.open,
        row0.side is None,
        row0.search is None,
        row0.aggregates is None,
        row0.stands is None,
        sets_lists(set, x, made, x.lists@.len()),
        reads_hidden(x, y),
        from.copies.keeps_none() && from.order@.len() == 0 ==> is_listed(
            from,
            to,
            x,
            y,
            set,
            gone,
            first,
            second,
            after.s.follows().says().rows,
        ),
    ensures
        walks_stage(k, from, after, to, s),
{
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_stage(q, t, s) implies carries(
        k,
        from,
        after,
        to,
        q,
        t,
        after_stage(q, t, s),
    ) by {
        let n = x.lists@.len();
        assert(placed(t, x, true) == x);
        let u = expanded(q, t, s);
        assert(after_stage(q, t, s) == u);
        lemma_not_columns(t.columns, x);
        assert(covers_computed(q, t, x));
        super::sourced::lemma_at_hand(k, q);
        assert(super::staged::reads_table(k, row0, q, t));
        let row = choose|row: Record| #[trigger]
            fits_row(q, t, row) && values_covered(q, t, x, row);
        let here = Scope {
            row,
            of: Map::empty(),
            params: Map::empty(),
            elements: Map::empty(),
            site: Site { run: arbitrary(), way: Seq::empty() },
        };
        assert(asks(on_row(q, t, row), w, here));
        lemma_values_mean(k, row0, after, row1, x, made, q, t, row, w, here);
        let v = super::frame::lemma_run_with(q, w, after.s.named());
        assert(asks(on_row(q, t, row), v, here));
        lemma_values_mean(k, row0, after, row1, x, made, q, t, row, v, here);
        lemma_computed_fits(q, t, s, x, y, Seq::empty());
        lemma_listed_columns(t, x, y, n);
        super::staged::lemma_at_work_on(k, after, from, q, t);
        assert(at_work(after, to, q, u));
        if had_room(k, after) && stands(k, from, q, t) {
            let named = after.s.named();
            lemma_first(k, row0, after, row1, x, set, made, from.plan.formal(), first, q, t);
            assert(covers_expand(q, listed_table(q, t, x), y));
            lemma_spread_plan(q, listed_table(q, t, x), y, named, first, second);
            lemma_last(q, t, s, x, y, named, gone, second, to.plan.formal());
        }
    }
}

/// A computed list is no column by its name.
pub(in crate::kql) proof fn lemma_not_columns(columns: Seq<(Text, Type)>, x: Expand)
    requires
        are_computed(columns, x),
    ensures
        !super::spread::are_lists(columns, x),
{
    assert(is_computed(columns, x.lists@[0]));
    if super::spread::are_lists(columns, x) {
        assert(super::spread::is_list(columns, x.lists@[0]));
    }
}

} // verus!
