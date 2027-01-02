//! That the `map` over the group of a `summarize` with expressions around its aggregates (#5243)
//! gives what the expressions mean.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{
    Fate, Scope, Site, Stop, Table as Tuples, Tuple, as_map, each_row, is_order,
};
use opentide_semantics::meaning::{World, table, term};
use opentide_semantics::module as means_as;
use opentide_semantics::nodes::{self, staying};
use opentide_semantics::value::{Record, Text, Value, in_order, with};
use vstd::prelude::*;

use super::super::Kql;
use super::super::beside::{lemma_without, without};
use super::super::extended::{always_there, bared, lemma_bare_each};
use super::super::frame::{
    asked, covered, given_everywhere, given_holds, goes_with, had_room, known, lemma_given_here,
    lemma_run_with, means_term, moment, plans_said, ready, walks_terms,
};
use super::super::grouped::rows::row_values;
use super::super::grouped::{
    after_sums, all_differ, as_fates, ask_says, covers_sums, sum_columns, sum_names, sums, sums_so,
    walks_sums,
};
use super::super::meaning::tables::grouped::{
    is_grouping, of_group, of_members, rows_at, summary_row,
};
use super::super::meaning::tables::rows::{in_any_order, in_order_of, reorders, then};
use super::super::meaning::tables::unbound;
use super::super::meaning::values::asks;
use super::super::meaning::{Asked, Tabled, found, kept_as, type_of, value};
use super::super::scalar::Row;
use super::super::sourced::{at_hand, hand, lemma_at_hand};
use super::super::staged::{
    all_fit, at_work, bare, bare_rows, carries, fits_row, gives, gives_so, lemma_at_work_on,
    lemma_more_named, may_name, runs, sees, stands, stood,
};
use super::super::stands::{lemma_stand_names_apart, stand_name, stands_so};
use super::super::tree::Expr;
use super::super::types::{Table, Type};
use super::lemma_around_type;
use super::rounds::*;
use crate::cql::flow::maps::lemma_replaces;
use crate::esql::value::doubled;
use crate::form::{Term, Value as _};
use crate::made::{says_plan, says_term};
use crate::told::applied::less;
use crate::told::applied::{
    lemma_less_map, lemma_over_in_order, lemma_over_map, lemma_with_in_order, lemma_with_map,
};
use crate::told::outcomes::{self, comes, worth_any};
use crate::told::rows::{lemma_map_each, mapped, set_fates, set_on};
use crate::told::{alike, lemma_each, lemma_is_order};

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
            at_work(k, from, q, t) && sees(q, w) && covers_sums(q, t, g.sums) ==> goes_with(
                unbound(q),
                k,
                mid,
            ),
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
        assert(goes_with(unbound(q), k, mid));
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
        goes_with(unbound(q), k, mid),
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
    lemma_at_hand(k, q);
    lemma_at_work_on(k, mid, from, q, t);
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
    // What the types are is no matter of the run: one that has the plans told says it.
    let run = lemma_run_with(q, w, after.s.named());
    assert(asks(one, run, here));
    lemma_walk_at(mid, row0, after, row1, g, made, q, t, members, row, run, here);
    if after.s.large().len() == k.s.large().len() {
        assert(mid.s.large().len() == k.s.large().len());
        if after.work < super::super::MOST_WORK {
            assert(had_room(k, after) && had_room(k, mid) && had_room(mid, after));
            assert(at_work(mid, few, q, u));
            assert forall|i: int| 0 <= i < g.sets.len() implies (#[trigger] made[i]).1 == type_of(
                of_group(q, t, Seq::empty()),
                g.sets[i].1,
            ) by {
                assert(means_term(made[i], one, run, here, g.sets[i].1));
                lemma_around_type(q, t, members, row, g.sets[i].1);
            }
            lemma_to_columns(q, t, few, to, g, set, gone, made);
            assert(to.split@ =~= Seq::empty());
            lemma_at_work_on(mid, after, few, q, u);
            assert(at_work(after, to, q, v));
            if stands(k, from, q, t) && may_name(k, after, t) {
                if t.beside is Some {
                    assert(mid.s.named() =~= k.s.named());
                }
                assert(stands(mid, few, q, u));
                lemma_rounds_gives(mid, row0, after, row1, few, g, set, gone, made, to, from, q, t);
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
            moment(of_members(q, t, members, row), mid.s.named()),
        ),
    ensures
        goes_with(unbound(q), mid, after),
        made.len() == g.sets.len(),
        had_room(mid, after) && plans_said(after.s.named(), w) ==> forall|i: int|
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
    assert(unbound(one) == unbound(q));
    if had_room(mid, after) && plans_said(after.s.named(), w) {
        assert(ready(one, w, mid, after));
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
proof fn lemma_each_single(n: nat, f: spec_fn(int) -> Fate<Seq<Record>>, r: spec_fn(int) -> Record)
    requires
        forall|i: int| 0 <= i < n ==> (#[trigger] f(i)) == Ok::<Seq<Record>, Stop>(seq![r(i)]),
    ensures
        each_row(n, f) == Ok::<Seq<Record>, Stop>(Seq::new(n, r)),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_each_single(m, f, r);
        assert(f(n - 1) == Ok::<Seq<Record>, Stop>(seq![r(n - 1)]));
        assert(Seq::new(m, r) + seq![r(n - 1)] =~= Seq::new(n, r));
    } else {
        assert(Seq::new(n, r) =~= Seq::<Record>::empty());
    }
}

/// A stop of the rows before it is the result's.
proof fn lemma_rounds_stop(q: Asked, t: Tabled, g: Rounding, stop: Stop)
    requires
        (after_sums(q, t, g.sums).may)(Err(stop)),
    ensures
        (after_rounds(q, t, g).may)(Err(stop)),
{
    let u = after_sums(q, t, g.sums);
    let before = then(t.may, sums(q, t, g.sums));
    let (h, order) = choose|h: Fate<Seq<Record>>, order: Seq<int>| #[trigger]
        reorders(before, h, order, Err(stop));
    assert(h == Err::<Seq<Record>, Stop>(stop));
    let b = choose|b: Fate<Seq<Record>>| #[trigger]
        (t.may)(b) && match b {
            Err(s) => h == Err::<Seq<Record>, Stop>(s),
            Ok(rows) => sums(q, t, g.sums)(rows)(h),
        };
    assert(b == Err::<Seq<Record>, Stop>(stop));
    let after = then(t.may, rounds(q, t, g));
    assert(after(Err(stop))) by {
        assert((t.may)(b));
    }
    assert(reorders(after, Err(stop), order, Err(stop)));
}

/// Whether a row is what the `map` may make of the row of one group.
spec fn is_given(
    q: Asked,
    t: Tabled,
    g: Rounding,
    src: Seq<Record>,
    groups: Seq<Seq<int>>,
    grouped: Seq<Record>,
    n: int,
    out: Record,
) -> bool {
    exists|vals: Seq<Value>| #[trigger]
        is_value_of(q, t, g, src, groups, grouped, n, vals) && is_set(g, grouped[n], vals, out)
}

/// Whether these are values of the expressions at the row of one group.
spec fn is_value_of(
    q: Asked,
    t: Tabled,
    g: Rounding,
    src: Seq<Record>,
    groups: Seq<Seq<int>>,
    grouped: Seq<Record>,
    n: int,
    vals: Seq<Value>,
) -> bool {
    &&& vals.len() == g.sets.len()
    &&& forall|k: int|
        0 <= k < g.sets.len() ==> value(
            of_members(q, t, rows_at(src, groups[n]), grouped[n]),
            g.sets[k].1,
        )(Ok(#[trigger] vals[k]))
}

/// The rows that the group gives are those of some rows of the table, in some order.
proof fn lemma_rounds_source(q: Asked, t: Tabled, g: Rounding, read: Seq<Record>) -> (r: (
    Seq<Record>,
    Seq<Seq<Value>>,
    Seq<Seq<int>>,
    Seq<Seq<Value>>,
    Seq<Record>,
    Seq<int>,
))
    requires
        (after_sums(q, t, g.sums).may)(Ok(read)),
    ensures
        (t.may)(Ok(r.0)),
        sums_so(q, t, g.sums, r.0, r.1, r.2, r.3, r.4),
        r.4.len() == r.2.len(),
        is_order(r.5, r.4.len()),
        read == in_order_of(r.4, r.5),
        read.len() == r.4.len(),
        forall|i: int| 0 <= i < read.len() ==> 0 <= #[trigger] r.5[i] < r.4.len(),
{
    let before = then(t.may, sums(q, t, g.sums));
    let (h, order) = choose|h: Fate<Seq<Record>>, order: Seq<int>| #[trigger]
        reorders(before, h, order, Ok(read));
    assert(before(h));
    let b = choose|b: Fate<Seq<Record>>| #[trigger]
        (t.may)(b) && match b {
            Err(stop) => h == Err::<Seq<Record>, Stop>(stop),
            Ok(src) => sums(q, t, g.sums)(src)(h),
        };
    assert(b is Ok && h is Ok);
    let src = b->Ok_0;
    let grouped = h->Ok_0;
    let (keyed, groups, says) = choose|
        keyed: Seq<Seq<Value>>,
        groups: Seq<Seq<int>>,
        says: Seq<Seq<Value>>,
    | #[trigger]
        sums_so(q, t, g.sums, src, keyed, groups, says, grouped);
    (src, keyed, groups, says, grouped, order)
}

/// The `map` makes one row of the row of a group.
proof fn lemma_rounds_one(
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
    of: Tuple,
    here: Scope,
    src: Seq<Record>,
    keyed: Seq<Seq<Value>>,
    groups: Seq<Seq<int>>,
    says: Seq<Seq<Value>>,
    grouped: Seq<Record>,
    n: int,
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
        given_everywhere(mid.given@, t.given, q, mid.s.named()),
        at_hand(hand(mid), unbound(q)),
        sees(q, w),
        plans_said(after.s.named(), w),
        here.row == of.row,
        bare(here),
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
        (t.may)(Ok(src)),
        sums_so(q, t, g.sums, src, keyed, groups, says, grouped),
        0 <= n < groups.len(),
        of.row == grouped[n],
        fits_row(q, after_sums(q, t, g.sums), of.row),
    ensures
        mapped(w, sets, None, drop, of, here) matches Ok(more) && more.len() == 1 && fits_row(
            q,
            after_rounds(q, t, g),
            more[0].row,
        ) && is_given(q, t, g, src, groups, grouped, n, more[0].row),
{
    let members = rows_at(src, groups[n]);
    let row = grouped[n];
    let one = of_members(q, t, members, row);
    lemma_row_holds(q, t, g, src, keyed, groups, says, grouped, n);
    assert(covers_sets(q, t, g, members, row));
    lemma_asked_group(mid, row0, from, g, q, t, members, row);
    assert(asks(one, w, here));
    lemma_walk_at(mid, row0, after, row1, g, made, q, t, members, row, w, here);
    assert forall|k: int, stop: Stop| 0 <= k < g.sets.len() implies !(#[trigger] value(
        one,
        g.sets[k].1,
    )(Err(stop))) by {
        let e = (g.sets[k]).1;
        assert(forall|s: Stop| !(#[trigger] value(one, e)(Err(s))));
    }
    let vals = lemma_mapped_row(w, here, one, g, set, gone, made, sets, drop, of);
    let out = mapped(w, sets, None, drop, of, here)->Ok_0[0].row;
    lemma_set_fits(q, t, g, members, row, vals, out);
    assert(is_value_of(q, t, g, src, groups, grouped, n, vals));
}

/// Such rows, one of each group in the order that they are read in, the result allows.
proof fn lemma_rounds_all(
    q: Asked,
    t: Tabled,
    g: Rounding,
    src: Seq<Record>,
    keyed: Seq<Seq<Value>>,
    groups: Seq<Seq<int>>,
    says: Seq<Seq<Value>>,
    grouped: Seq<Record>,
    order: Seq<int>,
    all: Seq<Record>,
)
    requires
        (t.may)(Ok(src)),
        sums_so(q, t, g.sums, src, keyed, groups, says, grouped),
        is_order(order, groups.len()),
        all.len() == groups.len(),
        forall|i: int|
            0 <= i < all.len() ==> is_given(
                q,
                t,
                g,
                src,
                groups,
                grouped,
                order[i],
                #[trigger] all[i],
            ),
    ensures
        (after_rounds(q, t, g).may)(Ok(all)),
{
    let len = groups.len();
    lemma_is_order(order, len);
    let at_of = |n: int| choose|i: int| 0 <= i < len && #[trigger] order[i] == n;
    let out = Seq::new(len, |n: int| all[at_of(n)]);
    let values = Seq::new(
        len,
        |n: int|
            choose|vals: Seq<Value>| #[trigger]
                is_value_of(q, t, g, src, groups, grouped, n, vals) && is_set(
                    g,
                    grouped[n],
                    vals,
                    all[at_of(n)],
                ),
    );
    assert forall|n: int| 0 <= n < len implies is_value_of(
        q,
        t,
        g,
        src,
        groups,
        grouped,
        n,
        #[trigger] values[n],
    ) && is_set(g, grouped[n], values[n], out[n]) by {
        assert(order.contains(n));
        let w0 = choose|i: int| 0 <= i < order.len() && order[i] == n;
        assert(0 <= w0 < len && order[w0] == n);
        let i = at_of(n);
        assert(0 <= i < len && order[i] == n);
        assert(is_given(q, t, g, src, groups, grouped, order[i], all[i]));
    }
    assert(rounds_so(q, t, g, src, keyed, groups, says, grouped, values, out)) by {
        assert forall|n: int| 0 <= n < groups.len() implies (#[trigger] values[n]).len()
            == g.sets.len() by {
            assert(is_value_of(q, t, g, src, groups, grouped, n, values[n]));
        }
        assert forall|n: int, k: int| 0 <= n < groups.len() && 0 <= k < g.sets.len() implies value(
            of_members(q, t, rows_at(src, groups[n]), grouped[n]),
            g.sets[k].1,
        )(Ok(#[trigger] values[n][k])) by {
            assert(is_value_of(q, t, g, src, groups, grouped, n, values[n]));
        }
        assert forall|n: int| 0 <= n < groups.len() implies is_set(
            g,
            grouped[n],
            values[n],
            #[trigger] out[n],
        ) by {
            assert(is_value_of(q, t, g, src, groups, grouped, n, values[n]));
        }
    }
    assert(rounds(q, t, g)(src)(Ok(out))) by {
        let f0 = Ok::<Seq<Record>, Stop>(out);
        assert(f0->Ok_0 == out);
    }
    let next = then(t.may, rounds(q, t, g));
    assert(next(Ok(out))) by {
        assert((t.may)(Ok::<Seq<Record>, Stop>(src)));
    }
    assert(all =~= in_order_of(out, order)) by {
        assert forall|i: int| 0 <= i < len implies all[i] == #[trigger] out[order[i]] by {
            let n = order[i];
            assert(order.contains(n));
            let j = at_of(n);
            assert(0 <= j < len && order[j] == n);
            assert(order.no_duplicates());
            assert(i == j);
        }
    }
    assert(reorders(next, Ok(out), order, Ok(all)));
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
        given_everywhere(mid.given@, t.given, q, mid.s.named()),
        at_hand(hand(mid), unbound(q)),
        sees(q, w),
        plans_said(after.s.named(), w),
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
    let v = after_rounds(q, t, g);
    let read = bare_rows(rows);
    let len = rows.len();
    let (src, keyed, groups, says, grouped, order) = lemma_rounds_source(q, t, g, read);
    assert(read.len() == len);
    assert(grouped.len() == groups.len() && len == groups.len());
    let f = |i: int| mapped(w, sets, None, drop, rows[i], at.part(9).on(i as nat, rows[i].row));
    let put = |i: int| f(i)->Ok_0[0].row;
    let pick = |i: int| bared(f(i));
    let all = Seq::new(len, put);
    assert forall|i: int| 0 <= i < len implies (#[trigger] pick(i)) == Ok::<Seq<Record>, Stop>(
        seq![put(i)],
    ) && fits_row(q, v, all[i]) && is_given(q, t, g, src, groups, grouped, order[i], all[i]) by {
        assert(0 <= order[i] < groups.len());
        assert(read[i] == rows[i].row && read[i] == grouped[order[i]]);
        assert(fits_row(q, after_sums(q, t, g.sums), read[i]));
        lemma_rounds_one(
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
            rows[i],
            at.part(9).on(i as nat, rows[i].row),
            src,
            keyed,
            groups,
            says,
            grouped,
            order[i],
        );
        assert(bare_rows(f(i)->Ok_0) =~= seq![put(i)]);
    }
    lemma_each_single(len, pick, put);
    lemma_bare_each(len, f, pick, |r: Record| true);
    assert(bared(each_row(len, f)) == Ok::<Seq<Record>, Stop>(all));
    assert forall|i: int| 0 <= i < all.len() implies fits_row(q, v, #[trigger] all[i]) by {
        assert(pick(i) is Ok);
    }
    assert forall|i: int| 0 <= i < len implies is_given(
        q,
        t,
        g,
        src,
        groups,
        grouped,
        order[i],
        #[trigger] all[i],
    ) by {
        assert(pick(i) is Ok);
    }
    lemma_rounds_all(q, t, g, src, keyed, groups, says, grouped, order, all);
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
        goes_with(unbound(q), mid, after),
        is_grouped_row(row0, from, g),
        q.rows == mid.s.follows().says().rows,
        t.columns == known(from.columns@),
        t.open == from.open,
        t.stored == Map::<Text, Text>::empty(),
        given_everywhere(mid.given@, t.given, q, mid.s.named()),
        at_hand(hand(mid), unbound(q)),
        is_rounded(few, to, g, set, gone, made),
        stands(mid, few, q, after_sums(q, t, g.sums)),
    ensures
        stands(after, to, q, after_rounds(q, t, g)),
{
    let u = after_sums(q, t, g.sums);
    let v = after_rounds(q, t, g);
    let named = after.s.named();
    lemma_more_named(few.plan.formal(), mid.s.named(), named, q, u);
    reveal(gives);
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(to.plan.formal(), p) && runs(q, w, named) && stood(
            v,
            at,
        ) implies #[trigger] gives_so(q, v, w, p, at) by {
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

// ------------------------------------------------------------------ names that differ
/// The map of a record whose names differ.
proof fn lemma_pairs_map(r: Record)
    requires
        forall|i: int, j: int| 0 <= i < j < r.len() ==> (#[trigger] r[i]).0 != (#[trigger] r[j]).0,
    ensures
        forall|i: int|
            0 <= i < r.len() ==> as_map(r).contains_key((#[trigger] r[i]).0) && as_map(r)[r[i].0]
                == r[i].1,
        forall|c: Text| #[trigger]
            as_map(r).contains_key(c) ==> exists|i: int|
                0 <= i < r.len() && (#[trigger] r[i]).0 == c,
    decreases r.len(),
{
    if r.len() > 0 {
        let rest = r.drop_last();
        lemma_pairs_map(rest);
        assert forall|i: int| 0 <= i < r.len() implies as_map(r).contains_key((#[trigger] r[i]).0)
            && as_map(r)[r[i].0] == r[i].1 by {
            if i < rest.len() {
                assert(rest[i] == r[i]);
                assert(r[i].0 != r.last().0);
            }
        }
        assert forall|c: Text| #[trigger] as_map(r).contains_key(c) implies exists|i: int|
            0 <= i < r.len() && (#[trigger] r[i]).0 == c by {
            if c != r.last().0 {
                assert(as_map(rest).contains_key(c));
                let i = choose|i: int| 0 <= i < rest.len() && (#[trigger] rest[i]).0 == c;
                assert(r[i].0 == c);
            } else {
                assert(r[r.len() - 1].0 == c);
            }
        }
    }
}

/// A column that is found is one of them.
proof fn lemma_found_among(columns: Seq<(Text, Type)>, name: Text, ty: Type)
    requires
        found(columns, name) == Some(ty),
    ensures
        exists|i: int| 0 <= i < columns.len() && #[trigger] columns[i] == (name, ty),
    decreases columns.len(),
{
    if columns[0].0 == name {
        assert(columns[0] == (name, ty));
    } else {
        let rest = columns.drop_first();
        lemma_found_among(rest, name, ty);
        let i = choose|i: int| 0 <= i < rest.len() && #[trigger] rest[i] == (name, ty);
        assert(columns[i + 1] == (name, ty));
    }
}

/// Where the names differ, each column is found.
proof fn lemma_found_there(columns: Seq<(Text, Type)>, i: int)
    requires
        0 <= i < columns.len(),
        forall|a: int, b: int|
            0 <= a < b < columns.len() ==> (#[trigger] columns[a]).0 != (#[trigger] columns[b]).0,
    ensures
        found(columns, columns[i].0) == Some(columns[i].1),
    decreases columns.len(),
{
    if i > 0 {
        let rest = columns.drop_first();
        assert(columns[0].0 != columns[i].0);
        assert(rest[i - 1] == columns[i]);
        assert forall|a: int, b: int| 0 <= a < b < rest.len() implies (#[trigger] rest[a]).0 != (
        #[trigger] rest[b]).0 by {
            assert(columns[a + 1].0 != columns[b + 1].0);
        }
        lemma_found_there(rest, i - 1);
    }
}

// ------------------------------------------------------------------ the rows of the group
/// A row made of names that differ holds each value under its name, and no other column.
proof fn lemma_summary_map(names: Seq<Text>, values: Seq<Value>, n: nat)
    requires
        n <= names.len(),
        n <= values.len(),
        forall|i: int, j: int| 0 <= i < j < names.len() ==> names[i] != names[j],
        forall|i: int| 0 <= i < names.len() ==> doubled(#[trigger] names[i]) == names[i],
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
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_summary_map(names, values, m);
        let before = summary_row(names, values, m);
        let (name, v) = (names[m as int], values[m as int]);
        let all = summary_row(names, values, n);
        assert(all == with(before, kept_as(Map::<Text, Text>::empty(), name), v));
        assert(doubled(names[m as int]) == name);
        assert(!Map::<Text, Text>::empty().dom().contains(name));
        assert(kept_as(Map::<Text, Text>::empty(), name) == name);
        lemma_with_map(before, name, v);
        lemma_with_in_order(before, name, v);
        assert forall|i: int| 0 <= i < n implies as_map(all).contains_key(#[trigger] names[i])
            && as_map(all)[names[i]] == values[i] by {
            if i < m {
                assert(names[i] != names[m as int]);
            }
        }
        assert forall|c: Text| #[trigger] as_map(all).contains_key(c) implies exists|i: int|
            0 <= i < n && #[trigger] names[i] == c by {
            if c != name {
                assert(as_map(before).contains_key(c));
                let i = choose|i: int| 0 <= i < m && #[trigger] names[i] == c;
                assert(0 <= i < n && names[i] == c);
            } else {
                assert(names[m as int] == c);
            }
        }
    }
}

/// A row of the group holds what may be said of each thing asked, and nothing else that looks
/// hidden; its rows are a group of the table's.
#[verifier::spinoff_prover]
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
        covers_sums(q, t, g.sums),
        (t.may)(Ok(rows)),
        sums_so(q, t, g.sums, rows, keyed, groups, says, out),
        0 <= n < groups.len(),
    ensures
        holds_asks(q, t, g, rows_at(rows, groups[n]), out[n]),
        is_of_table(t, rows_at(rows, groups[n])),
{
    let names = sum_names(g.sums);
    let values = row_values(keyed, groups[n], says[n]);
    let first = g.sums.keys.len() as int;
    let members = rows_at(rows, groups[n]);
    assert(names.len() == first + g.sums.asks.len());
    assert(is_grouping(
        keyed.map_values(|of: Seq<Value>| as_fates(of)),
        g.sums.keys.len() > 0,
        groups,
    ));
    assert(forall|i: int| 0 <= i < groups[n].len() ==> 0 <= #[trigger] groups[n][i] < rows.len());
    if g.sums.keys.len() > 0 {
        assert(groups[n].len() > 0);
    }
    assert(values.len() == names.len()) by {
        if g.sums.keys.len() > 0 {
            assert(0 <= groups[n][0] < rows.len());
            assert(keyed[groups[n][0]].len() == first);
        }
    }
    assert(all_differ(names));
    assert forall|i: int, j: int| 0 <= i < j < names.len() implies names[i] != names[j] by {}
    assert(names == sum_names(g.sums));
    lemma_summary_map(names, values, names.len());
    assert(out[n] == summary_row(names, values, names.len()));
    assert forall|k: int| 0 <= k < g.sums.asks.len() implies {
        let of = #[trigger] g.sums.asks[k];
        &&& as_map(out[n]).contains_key(of.name)
        &&& ask_says(q, t, members, of.said, as_map(out[n])[of.name])
    } by {
        assert(names[first + k] == g.sums.asks[k].name);
        assert(values[first + k] == says[n][k]);
        assert(ask_says(q, t, members, g.sums.asks[k].said, says[n][k]));
    }
    assert forall|ty: Type, start: nat| #[trigger]
        as_map(out[n]).contains_key(stand_name(ty, start)) implies hidden_names(g).contains(
        stand_name(ty, start),
    ) by {
        let i = choose|i: int| 0 <= i < names.len() && #[trigger] names[i] == stand_name(ty, start);
        if i < shown(g) {
            assert(round_name(g, i) == names[i]);
            assert(round_name(g, i) != stand_name(ty, start));
        }
        assert(names.skip(shown(g))[i - shown(g)] == names[i]);
    }
    assert((t.may)(Ok(rows)) && members == rows_at(rows, groups[n]));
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
        given_everywhere(k.given@, t.given, q, k.s.named()),
        at_hand(hand(k), unbound(q)),
        holds_asks(q, t, g, members, row),
    ensures
        asked(k, row0, of_members(q, t, members, row)),
        given_holds(
            k.given@,
            of_members(q, t, members, row).given,
            moment(of_members(q, t, members, row), k.s.named()),
        ),
{
    let one = of_members(q, t, members, row);
    lemma_given_here(k.given@, t.given, q, row, k.s.named());
    assert(unbound(one) == unbound(q));
    let list = g.list;
    assert forall|ty: Type, start: nat|
        #![trigger stand_name(ty, start)]
        as_map(one.row).dom().contains(stand_name(ty, start)) <==> exists|i: int|
            0 <= i < list.len() && (#[trigger] list[i]).0 as nat == start && list[i].1 == ty by {
        let name = stand_name(ty, start);
        if as_map(row).contains_key(name) {
            assert(hidden_names(g).contains(name));
            let i = choose|i: int| 0 <= i < hidden_names(g).len() && hidden_names(g)[i] == name;
            lemma_stand_names_apart(list[i].1, list[i].0 as nat, ty, start);
            assert(list[i].0 as nat == start && list[i].1 == ty);
        }
        if exists|i: int|
            0 <= i < list.len() && (#[trigger] list[i]).0 as nat == start && list[i].1 == ty {
            let i = choose|i: int|
                0 <= i < list.len() && (#[trigger] list[i]).0 as nat == start && list[i].1 == ty;
            let names = sum_names(g.sums);
            let m = shown(g) + i - g.sums.keys.len();
            assert(names.skip(shown(g))[i] == hidden_names(g)[i]);
            assert(names[shown(g) + i] == name);
            assert(0 <= m < g.sums.asks.len());
            assert(g.sums.asks[m].name == name);
        }
    }
    assert(stands_so(Some(list), one));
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
            0 <= k < g.sets.len() ==> means_term(#[trigger] made[k], one, w, here, g.sets[k].1),
        forall|k: int, stop: Stop|
            0 <= k < g.sets.len() ==> !(#[trigger] value(one, g.sets[k].1)(Err(stop))),
    ensures
        vals.len() == g.sets.len(),
        forall|k: int| 0 <= k < g.sets.len() ==> value(one, g.sets[k].1)(Ok(#[trigger] vals[k])),
        mapped(w, sets, None, drop, of, here) matches Ok(more) && more.len() == 1 && is_set(
            g,
            of.row,
            vals,
            more[0].row,
        ),
{
    let row = of.row;
    let fates = set_fates(w, sets, here);
    assert forall|k: int| 0 <= k < g.sets.len() implies value(one, g.sets[k].1)(#[trigger] fates[k])
        && fates[k] is Ok by {
        let there = here.part(k as nat);
        assert(means_term(made[k], one, w, here, g.sets[k].1));
        assert(worth_any(w, made[k].0, here, value(one, g.sets[k].1)));
        assert(set[k].1 == made[k].0);
        assert(sets[k].0 == set[k].0@);
        assert(says_term(set[k].1.formal(), sets[k].1));
        assert(comes(w, sets[k].1, here, value(one, g.sets[k].1)));
        reveal(comes);
        assert(alike(there, here));
        assert(value(one, g.sets[k].1)(term(w, sets[k].1, there)));
        if let Err(stop) = fates[k] {
            assert(!value(one, g.sets[k].1)(Err(stop)));
        }
    }
    let at = |i: int| fates[i];
    lemma_each(fates.len(), at);
    assert(outcomes::in_order(fates) == opentide_semantics::env::each(fates.len(), at));
    assert forall|i: int| 0 <= i < fates.len() implies (#[trigger] at(i)) is Ok by {
        assert(fates[i] is Ok);
    }
    let vals = outcomes::in_order(fates)->Ok_0;
    assert forall|k: int| 0 <= k < g.sets.len() implies value(one, g.sets[k].1)(
        Ok(#[trigger] vals[k]),
    ) by {
        assert(at(k) == Ok::<Value, Stop>(vals[k]));
    }
    let put = set_on(row, sets, None, drop, vals);
    let names = hidden_names(g);
    let keep: Option<means_as::Naming> = None;
    let stays = |c: (Text, Value)|
        !nodes::names_it(drop, c.0) && match keep {
            Some(of) => nodes::names_it(of, c.0),
            None => true,
        };
    let hidden = |c: Text| names.contains(c);
    let left = |c: (Text, Value)| !hidden(c.0);
    assert forall|c: (Text, Value)| #[trigger] stays(c) == left(c) by {
        assert(drop.like =~= Seq::empty());
    }
    assert(stays =~= left);
    assert(without(row, names) == less(row, hidden));
    assert(less(row, hidden) == row.filter(left));
    assert(staying(row, keep, drop) =~= without(row, names));
    assert(Seq::new(sets.len(), |k: int| (sets[k].0, vals[k])) =~= Seq::new(
        g.sets.len(),
        |k: int| (g.sets[k].0, vals[k]),
    )) by {
        assert forall|k: int| 0 <= k < sets.len() implies (#[trigger] sets[k]).0 == g.sets[k].0 by {
            assert(set[k].0@ == g.sets[k].0);
        }
    }
    assert(is_set(g, row, vals, put));
    vals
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
    let more = round_columns(q, t, g);
    assert(known(to.columns@) =~= more) by {
        assert forall|i: int| 0 <= i < g.from.len() implies known(to.columns@)[i]
            == #[trigger] more[i] by {
            let j = g.from[i];
            assert(to.columns@[i].0@ == round_name(g, j));
            if j < shown(g) {
                assert(known(few.columns@)[j] == sum_columns(q, t, g.sums)[j]);
            } else {
                assert(made[j - shown(g)].1 == type_of(
                    of_group(q, t, Seq::empty()),
                    g.sets[j - shown(g)].1,
                ));
            }
        }
    }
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
        covers_rounds(q, t, g),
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
    let v = after_rounds(q, t, g);
    let u = after_sums(q, t, g.sums);
    let names = hidden_names(g);
    let hidden = |c: Text| names.contains(c);
    let zip = Seq::new(g.sets.len(), |k: int| (g.sets[k].0, vals[k]));
    let kept = without(row, names);
    assert(in_order(row));
    assert(kept == less(row, hidden));
    lemma_without(row, names);
    lemma_over_in_order(kept, zip);
    lemma_over_map(kept, zip);
    lemma_less_map(row, hidden);
    let first = shown(g);
    assert(sum_names(g.sums).skip(first).len() == sum_names(g.sums).len() - first);
    assert(g.from.len() == first + g.sets.len());
    assert forall|k: int, l: int| 0 <= k < l < zip.len() implies (#[trigger] zip[k]).0 != (
    #[trigger] zip[l]).0 by {
        assert(round_name(g, first + k) != round_name(g, first + l));
    }
    lemma_pairs_map(zip);
    assert forall|name: Text| #[trigger]
        found(v.columns, name) == Some(Type::Str) && q.names.contains(name) implies as_map(
        out,
    ).contains_key(kept_as(v.stored, name)) && !(opentide_semantics::value::one(
        as_map(out)[kept_as(v.stored, name)],
    ) is Missing) by {
        lemma_found_among(v.columns, name, Type::Str);
        let c = choose|c: int|
            0 <= c < v.columns.len() && #[trigger] v.columns[c] == (name, Type::Str);
        let i = g.from[c];
        assert(name == round_name(g, i) && round_type(q, t, g, i) == Type::Str);
        assert(!v.stored.dom().contains(name));
        if i < first {
            assert(doubled(sum_names(g.sums)[i]) == sum_names(g.sums)[i]);
            assert(u.columns[i] == (name, Type::Str));
            assert forall|a: int, b: int| 0 <= a < b < u.columns.len() implies (
            #[trigger] u.columns[a]).0 != (#[trigger] u.columns[b]).0 by {
                assert(sum_names(g.sums)[a] != sum_names(g.sums)[b]);
            }
            lemma_found_there(u.columns, i);
            assert(found(u.columns, name) == Some(Type::Str));
            assert(!u.stored.dom().contains(name));
            assert(as_map(row).contains_key(name));
            assert(!hidden(name)) by {
                if names.contains(name) {
                    let h = choose|h: int| 0 <= h < names.len() && names[h] == name;
                    assert(round_name(g, i) != stand_name(g.list[h].1, g.list[h].0 as nat));
                }
            }
            assert forall|k: int| 0 <= k < zip.len() implies (#[trigger] zip[k]).0 != name by {
                assert(round_name(g, i) != round_name(g, first + k));
            }
            assert(!as_map(zip).contains_key(name));
        } else {
            let k = i - first;
            let e = g.sets[k].1;
            assert(doubled((g.sets[k]).0) == g.sets[k].0);
            assert(zip[k] == (name, vals[k]));
            lemma_around_type(q, t, members, row, e);
            let here = of_members(q, t, members, row);
            assert(type_of(here, e) == Type::Str);
            assert(always_there(value(here, e)));
            assert(value(here, e)(Ok(vals[k])));
        }
    }
}

} // verus!
