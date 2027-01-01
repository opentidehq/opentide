//! That the `map` over the group of a `summarize` with expressions around its aggregates (#5243)
//! gives what the expressions mean.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{
    Fate, Scope, Site, Stop, Table as Tuples, Tuple, as_map, each_row, is_order,
};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::value::{Record, Text, Value, in_order};
use vstd::prelude::*;

use super::super::Kql;
use super::super::beside::{lemma_without, without};
use super::super::extended::bared;
use super::super::frame::{
    asked, covered, given_everywhere, given_holds, goes_on, had_room, known, means_term, moment,
    ready, walks_terms,
};
use super::super::grouped::{Summing, after_sums, sum_columns, covers_sums, sum_names, sums_so, walks_sums};
use super::super::meaning::tables::grouped::{of_group, of_members, rows_at, summary_row};
use super::super::meaning::tables::rows::{in_any_order, in_order_of};
use super::super::meaning::values::asks;
use super::super::meaning::{Asked, Tabled, found, type_of, value};
use super::super::scalar::Row;
use super::super::staged::{
    all_fit, at_work, bare, bare_rows, carries, fits_row, gives, gives_so, runs, sees, stands,
};
use super::super::stands::stand_name;
use super::super::tree::Expr;
use super::super::types::{Table, Type};
use super::lemma_around_type;
use super::rounds::*;
use crate::cql::flow::maps::lemma_replaces;
use crate::form::{Term, Value as _};
use crate::made::{says_plan, says_term};
use crate::told::rows::{lemma_map_each, mapped};

verus! {

/// The `map` over the group gives what the expressions mean.
pub(in crate::kql) proof fn lemma_rounds(
    k: Kql,
    from: Table,
    mid: Kql,
    few: Table,
    row0: Row,
    after: Kql,
    row1: Row,
    g: Rounding,
    set: Seq<(String, Term)>,
    gone: Seq<String>,
    made: Seq<(Term, Type)>,
    to: Table,
)
    requires
        tells_rounds(g),
        walks_sums(k, from, mid, few, g.sums),
        // The group met no more than the walk of its terms says, also where a part of it was
        // too large: `walks_sums` says nothing of `mid` then.
        forall|q: Asked, w: World, t: Tabled|
            #![trigger at_work(k, from, q, t), sees(q, w)]
            at_work(k, from, q, t) && sees(q, w) && covers_sums(q, t, g.sums) ==> goes_on(k, mid),
        is_grouped_row(row0, from, g),
        walks_terms(mid, row0, after, row1, g.sets.map_values(|s: (Text, Expr)| s.1), made),
        few.columns@.len() == sum_names(g.sums).len(),
        is_rounded(few, to, g, set, gone, made),
    ensures
        walks_rounds(k, from, after, to, g),
{
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_rounds(q, t, g) implies carries(
        k,
        from,
        after,
        to,
        q,
        t,
        after_rounds(q, t, g),
    ) by {
        assert(covers_sums(q, t, g.sums));
        assert(goes_on(k, mid));
        assert(carries(k, from, mid, few, q, t, after_sums(q, t, g.sums)));
        lemma_rounds_carry(k, from, mid, few, row0, after, row1, g, set, gone, made, to, q, w, t);
    }
}

/// The same for one query, its rows and the table before.
proof fn lemma_rounds_carry(
    k: Kql,
    from: Table,
    mid: Kql,
    few: Table,
    row0: Row,
    after: Kql,
    row1: Row,
    g: Rounding,
    set: Seq<(String, Term)>,
    gone: Seq<String>,
    made: Seq<(Term, Type)>,
    to: Table,
    q: Asked,
    w: World,
    t: Tabled,
)
    requires
        covers_rounds(q, t, g),
        at_work(k, from, q, t),
        sees(q, w),
        goes_on(k, mid),
        carries(k, from, mid, few, q, t, after_sums(q, t, g.sums)),
        is_grouped_row(row0, from, g),
        walks_terms(mid, row0, after, row1, exprs(g), made),
        few.columns@.len() == sum_names(g.sums).len(),
        is_rounded(few, to, g, set, gone, made),
    ensures
        carries(k, from, after, to, q, t, after_rounds(q, t, g)),
{
    let u = after_sums(q, t, g.sums);
    let v = after_rounds(q, t, g);
    let (members, row) = choose|members: Seq<Record>, row: Record| #[trigger]
        holds_asks(q, t, g, members, row) && covers_sets(q, t, g, members, row);
    let one = of_members(q, t, members, row);
    let here = Scope {
        row,
        of: Map::empty(),
        params: Map::empty(),
        elements: Map::empty(),
        site: Site { run: arbitrary(), way: Seq::empty() },
    };
    lemma_asked_group(mid, row0, from, g, q, t, members, row);
    assert(asks(one, w, here));
    lemma_walk_at(mid, row0, after, row1, g, made, q, t, members, row, w, here);
    if after.s.large().len() == k.s.large().len() {
        assert(mid.s.large().len() == k.s.large().len());
        if after.work < super::super::MOST_WORK {
            assert(had_room(k, after) && had_room(k, mid) && had_room(mid, after));
            assert(at_work(mid, few, q, u));
            assert forall|i: int| 0 <= i < g.sets.len() implies (#[trigger] made[i]).1 == type_of(
                of_group(q, t, Seq::empty()),
                g.sets[i].1,
            ) by {
                assert(means_term(made[i], one, w, here, g.sets[i].1));
                lemma_around_type(q, t, members, row, g.sets[i].1);
            }
            lemma_to_columns(q, t, few, to, g, set, gone, made);
            assert(to.split@ =~= Seq::empty());
            assert(at_work(after, to, q, v));
            if stands(k, from, q, t) {
                assert(stands(mid, few, q, u));
                lemma_rounds_gives(
                    mid,
                    row0,
                    after,
                    row1,
                    few,
                    g,
                    set,
                    gone,
                    made,
                    to,
                    from,
                    q,
                    t,
                );
            }
        }
    }
}

/// The expressions alone.
pub(in crate::kql) open spec fn exprs(g: Rounding) -> Seq<Expr> {
    g.sets.map_values(|s: (Text, Expr)| s.1)
}

/// What the walk of the expressions promises at one row of the group.
proof fn lemma_walk_at(
    mid: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    g: Rounding,
    made: Seq<(Term, Type)>,
    q: Asked,
    t: Tabled,
    members: Seq<Record>,
    row: Record,
    w: World,
    here: Scope,
)
    requires
        walks_terms(mid, row0, after, row1, exprs(g), made),
        covers_sets(q, t, g, members, row),
        asked(mid, row0, of_members(q, t, members, row)),
        asks(of_members(q, t, members, row), w, here),
        given_holds(
            mid.given@,
            of_members(q, t, members, row).given,
            moment(of_members(q, t, members, row)),
        ),
    ensures
        goes_on(mid, after),
        made.len() == g.sets.len(),
        had_room(mid, after) ==> forall|i: int|
            0 <= i < g.sets.len() ==> means_term(
                #[trigger] made[i],
                of_members(q, t, members, row),
                w,
                here,
                g.sets[i].1,
            ),
{
    let one = of_members(q, t, members, row);
    let of = exprs(g);
    assert forall|i: int| 0 <= i < of.len() implies covered(one, #[trigger] of[i]) by {
        assert(of[i] == g.sets[i].1);
    }
    if had_room(mid, after) {
        assert(ready(one, mid, after));
        assert forall|i: int| 0 <= i < g.sets.len() implies means_term(
            #[trigger] made[i],
            one,
            w,
            here,
            g.sets[i].1,
        ) by {
            assert(of[i] == g.sets[i].1);
        }
    }
}

// ------------------------------------------------------------------ the plan
/// Rows that are made one by one, one of each, are all of them.
proof fn lemma_each_single(
    n: nat,
    f: spec_fn(int) -> Fate<Seq<Record>>,
    r: spec_fn(int) -> Record,
)
    requires
        forall|i: int| 0 <= i < n ==> (#[trigger] f(i)) == Ok::<Seq<Record>, Stop>(seq![r(i)]),
    ensures
        each_row(n, f) == Ok::<Seq<Record>, Stop>(Seq::new(n, r)),
    decreases n,
{
    admit();
}

/// A stop of the rows before it is the result's.
proof fn lemma_rounds_stop(q: Asked, t: Tabled, g: Rounding, stop: Stop)
    requires
        (after_sums(q, t, g.sums).may)(Err(stop)),
    ensures
        (after_rounds(q, t, g).may)(Err(stop)),
{
    admit();
}

/// What the `map` makes of rows that the group gives, the result allows.
proof fn lemma_rounds_rows(
    mid: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    from: Table,
    g: Rounding,
    set: Seq<(String, Term)>,
    gone: Seq<String>,
    made: Seq<(Term, Type)>,
    q: Asked,
    t: Tabled,
    w: World,
    sets: Seq<(Text, means_as::Term)>,
    drop: means_as::Naming,
    rows: Tuples,
    at: Scope,
)
    requires
        covers_rounds(q, t, g),
        walks_terms(mid, row0, after, row1, exprs(g), made),
        had_room(mid, after),
        is_grouped_row(row0, from, g),
        q.rows == mid.s.follows().says().rows,
        t.columns == known(from.columns@),
        t.open == from.open,
        t.stored == Map::<Text, Text>::empty(),
        given_everywhere(mid.given@, t.given, q),
        sees(q, w),
        bare(at),
        set.len() == g.sets.len(),
        made.len() == g.sets.len(),
        sets.len() == set.len(),
        forall|i: int|
            0 <= i < set.len() ==> (#[trigger] set[i]).0@ == g.sets[i].0 && set[i].1 == made[i].0,
        forall|i: int|
            0 <= i < set.len() ==> (#[trigger] sets[i]).0 == set[i].0@ && says_term(
                set[i].1.formal(),
                sets[i].1,
            ),
        gone.map_values(|x: String| x@) == hidden_names(g),
        drop.names == hidden_names(g),
        drop.like.len() == 0,
        (after_sums(q, t, g.sums).may)(Ok(bare_rows(rows))),
        all_fit(q, after_sums(q, t, g.sums), bare_rows(rows)),
    ensures
        ({
            let got = bared(
                each_row(
                    rows.len(),
                    |i: int|
                        mapped(w, sets, None, drop, rows[i], at.part(9).on(i as nat, rows[i].row)),
                ),
            );
            got matches Ok(all) && (after_rounds(q, t, g).may)(Ok(all)) && all_fit(
                q,
                after_rounds(q, t, g),
                all,
            )
        }),
{
    admit();
}

/// So the plan of the new table gives what the result allows.
proof fn lemma_rounds_gives(
    mid: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    few: Table,
    g: Rounding,
    set: Seq<(String, Term)>,
    gone: Seq<String>,
    made: Seq<(Term, Type)>,
    to: Table,
    from: Table,
    q: Asked,
    t: Tabled,
)
    requires
        covers_rounds(q, t, g),
        walks_terms(mid, row0, after, row1, exprs(g), made),
        had_room(mid, after),
        goes_on(mid, after),
        is_grouped_row(row0, from, g),
        q.rows == mid.s.follows().says().rows,
        t.columns == known(from.columns@),
        t.open == from.open,
        t.stored == Map::<Text, Text>::empty(),
        given_everywhere(mid.given@, t.given, q),
        is_rounded(few, to, g, set, gone, made),
        stands(mid, few, q, after_sums(q, t, g.sums)),
    ensures
        stands(after, to, q, after_rounds(q, t, g)),
{
    reveal(gives);
    let u = after_sums(q, t, g.sums);
    let v = after_rounds(q, t, g);
    let named = mid.s.named();
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(to.plan.formal(), p) && runs(q, w, named) && bare(at) implies #[trigger] gives_so(
        q,
        v,
        w,
        p,
        at,
    ) by {
        lemma_replaces(to.plan.formal(), few.plan.formal(), set, gone, p);
        if let means_as::Plan::Map { input, set: sets, keep, drop } = p {
            assert(gives_so(q, u, w, *input, at.part(0)));
            lemma_map_each(w, p, at);
            match table(w, *input, at.part(0)) {
                Err(stop) => {
                    lemma_rounds_stop(q, t, g, stop);
                },
                Ok(rows) => {
                    lemma_rounds_rows(
                        mid,
                        row0,
                        after,
                        row1,
                        from,
                        g,
                        set,
                        gone,
                        made,
                        q,
                        t,
                        w,
                        sets,
                        drop,
                        rows,
                        at,
                    );
                },
            }
        }
    }
}

// ------------------------------------------------------------------ the rows of the group
/// A row made of names that differ holds each value under its name, and no other column.
proof fn lemma_summary_map(names: Seq<Text>, values: Seq<Value>, n: nat)
    requires
        n <= names.len(),
        n <= values.len(),
        forall|i: int, j: int| 0 <= i < j < names.len() ==> names[i] != names[j],
    ensures
        in_order(summary_row(names, values, n)),
        forall|i: int|
            0 <= i < n ==> as_map(summary_row(names, values, n)).contains_key(#[trigger] names[i])
                && as_map(summary_row(names, values, n))[names[i]] == values[i],
        forall|c: Text| #[trigger]
            as_map(summary_row(names, values, n)).contains_key(c) ==> exists|i: int|
                0 <= i < n && #[trigger] names[i] == c,
    decreases n,
{
    admit();
}

/// A row of the group holds what may be said of each thing asked, and nothing else that looks
/// hidden; its rows are a group of the table's.
proof fn lemma_row_holds(
    q: Asked,
    t: Tabled,
    g: Rounding,
    rows: Seq<Record>,
    keyed: Seq<Seq<Value>>,
    groups: Seq<Seq<int>>,
    says: Seq<Seq<Value>>,
    out: Seq<Record>,
    n: int,
)
    requires
        tells_rounds(g),
        (t.may)(Ok(rows)),
        sums_so(q, t, g.sums, rows, keyed, groups, says, out),
        0 <= n < groups.len(),
    ensures
        holds_asks(q, t, g, rows_at(rows, groups[n]), out[n]),
        is_of_table(t, rows_at(rows, groups[n])),
{
    admit();
}

// ------------------------------------------------------------------ the row of a group is asked
/// A row of the group is one that the walk of the expressions may be asked of.
proof fn lemma_asked_group(
    k: Kql,
    row0: Row,
    from: Table,
    g: Rounding,
    q: Asked,
    t: Tabled,
    members: Seq<Record>,
    row: Record,
)
    requires
        tells_rounds(g),
        is_grouped_row(row0, from, g),
        q.rows == k.s.follows().says().rows,
        t.columns == known(from.columns@),
        t.open == from.open,
        t.stored == Map::<Text, Text>::empty(),
        given_everywhere(k.given@, t.given, q),
        holds_asks(q, t, g, members, row),
    ensures
        asked(k, row0, of_members(q, t, members, row)),
        given_holds(
            k.given@,
            of_members(q, t, members, row).given,
            moment(of_members(q, t, members, row)),
        ),
{
    admit();
}

// ------------------------------------------------------------------ what the `map` makes
/// The terms made of the expressions give values of them at a row, and what the `map` makes of
/// it is that row set.
proof fn lemma_mapped_row(
    w: World,
    here: Scope,
    one: Asked,
    g: Rounding,
    set: Seq<(String, Term)>,
    gone: Seq<String>,
    made: Seq<(Term, Type)>,
    sets: Seq<(Text, means_as::Term)>,
    drop: means_as::Naming,
    of: Tuple,
) -> (vals: Seq<Value>)
    requires
        set.len() == g.sets.len(),
        made.len() == g.sets.len(),
        sets.len() == set.len(),
        forall|k: int|
            0 <= k < set.len() ==> (#[trigger] set[k]).0@ == g.sets[k].0 && set[k].1 == made[k].0,
        forall|k: int|
            0 <= k < set.len() ==> (#[trigger] sets[k]).0 == set[k].0@ && says_term(
                set[k].1.formal(),
                sets[k].1,
            ),
        gone.map_values(|x: String| x@) == hidden_names(g),
        drop.names == hidden_names(g),
        drop.like.len() == 0,
        forall|k: int|
            0 <= k < g.sets.len() ==> means_term(
                #[trigger] made[k],
                one,
                w,
                here,
                g.sets[k].1,
            ),
        forall|k: int, stop: Stop|
            0 <= k < g.sets.len() ==> !(#[trigger] value(one, g.sets[k].1)(Err(stop))),
    ensures
        vals.len() == g.sets.len(),
        forall|k: int|
            0 <= k < g.sets.len() ==> value(one, g.sets[k].1)(Ok(#[trigger] vals[k])),
        mapped(w, sets, None, drop, of, here) matches Ok(more) && more.len()
            == 1 && is_set(g, of.row, vals, more[0].row),
{
    admit();
    arbitrary()
}

// ------------------------------------------------------------------ the columns
/// The columns that the lowering names are those of the result.
proof fn lemma_to_columns(
    q: Asked,
    t: Tabled,
    few: Table,
    to: Table,
    g: Rounding,
    set: Seq<(String, Term)>,
    gone: Seq<String>,
    made: Seq<(Term, Type)>,
)
    requires
        tells_rounds(g),
        few.columns@.len() == sum_names(g.sums).len(),
        is_rounded(few, to, g, set, gone, made),
        known(few.columns@) == sum_columns(q, t, g.sums),
        forall|k: int|
            0 <= k < g.sets.len() ==> (#[trigger] made[k]).1 == type_of(
                of_group(q, t, Seq::empty()),
                g.sets[k].1,
            ),
    ensures
        known(to.columns@) == round_columns(q, t, g),
{
    admit();
}

/// A row that is set fits the result, where the row of the group fits the group.
proof fn lemma_set_fits(
    q: Asked,
    t: Tabled,
    g: Rounding,
    members: Seq<Record>,
    row: Record,
    vals: Seq<Value>,
    out: Record,
)
    requires
        tells_rounds(g),
        fits_row(q, after_sums(q, t, g.sums), row),
        covers_sets(q, t, g, members, row),
        vals.len() == g.sets.len(),
        forall|k: int|
            0 <= k < g.sets.len() ==> value(of_members(q, t, members, row), g.sets[k].1)(
                Ok(#[trigger] vals[k]),
            ),
        is_set(g, row, vals, out),
    ensures
        fits_row(q, after_rounds(q, t, g), out),
{
    admit();
}

} // verus!
