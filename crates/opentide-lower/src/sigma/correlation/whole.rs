//! That the parts of the lowering of a correlation together find what it means: the columns, then
//! the occurrences, or the numbers and the rows that meet the condition.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Env, Fate, Scope, Stop, Table, Tuple, behind, each};
use opentide_semantics::equation::union_is;
use opentide_semantics::meaning::{World, table, tables};
use opentide_semantics::module as means;
use opentide_semantics::sequence::Who;
use opentide_semantics::value::{Record, Text, Value, key};
use opentide_sigma::rule::Correlation;
use vstd::prelude::*;

use super::super::correlated::{
    Hit, Rules, are_read, as_a_number, as_key, counted_for, counts, counts_values, fields_of,
    give_the_same,
    has_same, holds_at,
    is_first_part, is_grouped, is_part, looks_near, meets_all, numbers, once, one_value, read_for,
    same_hits, some_of, under,
};
use super::super::detection::{lemma_union_of, together};
use super::says::{
    Cut, all_give_columns, all_happened, all_lined_up, all_prepared, are_cut, are_plans, are_tables,
    by_column, can_compare, correlates, cut_hits, cut_rows, gives_columns, gives_firsts,
    gives_numbers, gives_occurrences, gives_what_passes, happened, have_the_same, has_all_numbers, has_columns,
    has_firsts, has_found, has_numbers, has_once, has_table, has_the_numbers, has_what_passes, held,
    hit_of, hits_of, is_counted, is_counted_in, is_cut, is_first_row, is_found, is_found_in,
    is_made, is_near_each_other, is_numbered, is_own, is_time, keeps, keeps_first, nth_column,
    one_stops, passes, prepared, prepares, prepares_as, read_column, reading, readings, reads_once,
    rows_of, same_but_made, same_fields, same_rows_of, same_under, seen, value_column,
};
use super::sequence::rows::{lemma_at, lemma_find, off};
use super::windows::totals::{lemma_as_a_number, lemma_key_text};
use crate::form::{Plan, Value as _};
use crate::made::says_plan;
use crate::told::lemma_each;
use crate::told::windowed::{input_at, lemma_union_rows};

verus! {

/// Whether each plan of `ps` has the rows of the one of `qs` at its place, with the columns.
pub(super) open spec fn all_have_columns(
    rules: Rules,
    of: Correlation,
    qs: Seq<means::Plan>,
    ps: Seq<means::Plan>,
) -> bool {
    &&& qs.len() == ps.len()
    &&& qs.len() == of.rules@.len()
    &&& forall|n: int|
        0 <= n < ps.len() ==> gives_columns(rules, of, n, #[trigger] qs[n], #[trigger] ps[n])
}

/// Whether a plan is that of the rule at place `n`, below one that has the columns.
spec fn is_below(
    rules: Rules,
    of: Correlation,
    inputs: Seq<Plan>,
    ps: Seq<means::Plan>,
    n: int,
    q: means::Plan,
) -> bool {
    says_plan(inputs[n].formal(), q) && gives_columns(rules, of, n, q, ps[n])
}

/// Whether there is one.
spec fn has_below(
    rules: Rules,
    of: Correlation,
    inputs: Seq<Plan>,
    ps: Seq<means::Plan>,
    n: int,
) -> bool {
    exists|q: means::Plan| #[trigger] is_below(rules, of, inputs, ps, n, q)
}

/// The plans of the rules below some that have the columns.
pub(super) proof fn lemma_below(
    rules: Rules,
    of: Correlation,
    inputs: Seq<Plan>,
    made: Seq<Plan>,
    ps: Seq<means::Plan>,
) -> (qs: Seq<means::Plan>)
    requires
        all_give_columns(rules, of, inputs, made),
        are_plans(made, ps),
    ensures
        are_plans(inputs, qs),
        all_have_columns(rules, of, qs, ps),
{
    let is = |n: int, q: means::Plan| is_below(rules, of, inputs, ps, n, q);
    assert forall|n: int| 0 <= n < ps.len() implies #[trigger] has_below(
        rules,
        of,
        inputs,
        ps,
        n,
    ) by {
        assert(says_plan(made[n].formal(), ps[n]));
        let q = choose|q: means::Plan| #[trigger]
            says_plan(inputs[n].formal(), q) && gives_columns(rules, of, n, q, ps[n]);
        assert(is_below(rules, of, inputs, ps, n, q));
    }
    let qs = Seq::new(
        ps.len(),
        |n: int| choose|q: means::Plan| #[trigger] is_below(rules, of, inputs, ps, n, q),
    );
    assert forall|n: int| 0 <= n < ps.len() implies is(n, #[trigger] qs[n]) by {
        assert(has_below(rules, of, inputs, ps, n));
    }
    assert forall|n: int| 0 <= n < qs.len() implies says_plan(
        (#[trigger] inputs[n]).formal(),
        qs[n],
    ) by {
        assert(is(n, qs[n]));
    }
    qs
}

/// Where one of the plans with the columns stops, one of those below does.
proof fn lemma_stops(
    rules: Rules,
    of: Correlation,
    qs: Seq<means::Plan>,
    ps: Seq<means::Plan>,
    w: World,
    stop: Stop,
)
    requires
        all_have_columns(rules, of, qs, ps),
        one_stops(w, ps, stop),
    ensures
        one_stops(w, qs, stop),
{
    let (n, at) = choose|n: int, at: Scope|
        0 <= n < ps.len() && #[trigger] table(w, ps[n], at) == Err::<Table, Stop>(stop);
    assert(gives_columns(rules, of, n, qs[n], ps[n]));
    assert(has_columns(rules, of, n, w, qs[n], table(w, ps[n], at)));
}

/// Whether the rows of `to`, for each rule, are those of `from` with the columns, where these are
/// of something that happened.
spec fn all_prepare(
    e: Env,
    rules: Rules,
    of: Correlation,
    from: Seq<Table>,
    to: Seq<Table>,
) -> bool {
    &&& from.len() == to.len()
    &&& from.len() == of.rules@.len()
    &&& forall|n: int|
        0 <= n < from.len() ==> prepares(e, rules, of, n, #[trigger] from[n], #[trigger] to[n])
}

/// Whether a table is that of the rule at place `n`, below the one with the columns.
spec fn is_table_below(
    rules: Rules,
    of: Correlation,
    qs: Seq<means::Plan>,
    w: World,
    to: Seq<Table>,
    n: int,
    one: Table,
) -> bool {
    &&& has_table(w, qs[n], one)
    &&& (forall|i: int| 0 <= i < one.len() ==> happened(rules, of, n, #[trigger] one[i]))
        ==> prepares(w.env, rules, of, n, one, to[n])
}

/// Whether there is one.
spec fn has_table_below(
    rules: Rules,
    of: Correlation,
    qs: Seq<means::Plan>,
    w: World,
    to: Seq<Table>,
    n: int,
) -> bool {
    exists|one: Table| #[trigger] is_table_below(rules, of, qs, w, to, n, one)
}

/// The tables below those with the columns.
proof fn lemma_tables_below(
    rules: Rules,
    of: Correlation,
    qs: Seq<means::Plan>,
    ps: Seq<means::Plan>,
    w: World,
    to: Seq<Table>,
) -> (from: Seq<Table>)
    requires
        all_have_columns(rules, of, qs, ps),
        are_tables(w, ps, to),
    ensures
        are_tables(w, qs, from),
        all_happened(rules, of, from) ==> all_prepare(w.env, rules, of, from, to),
{
    let is = |n: int, one: Table| is_table_below(rules, of, qs, w, to, n, one);
    assert forall|n: int| 0 <= n < ps.len() implies #[trigger] has_table_below(
        rules,
        of,
        qs,
        w,
        to,
        n,
    ) by {
        assert(has_table(w, ps[n], to[n]));
        let at = choose|at: Scope| #[trigger] table(w, ps[n], at) == Ok::<Table, Stop>(to[n]);
        assert(gives_columns(rules, of, n, qs[n], ps[n]));
        assert(has_columns(rules, of, n, w, qs[n], table(w, ps[n], at)));
        let below = choose|below: Scope|
            match #[trigger] table(w, qs[n], below) {
                Err(stop) => table(w, ps[n], at) == Err::<Table, Stop>(stop),
                Ok(from) => table(w, ps[n], at) matches Ok(to) && ((forall|i: int|
                    0 <= i < from.len() ==> happened(rules, of, n, #[trigger] from[i]))
                    ==> prepares(w.env, rules, of, n, from, to)),
            };
        assert(is_table_below(rules, of, qs, w, to, n, table(w, qs[n], below)->Ok_0));
    }
    let from = Seq::new(
        ps.len(),
        |n: int| choose|one: Table| #[trigger] is_table_below(rules, of, qs, w, to, n, one),
    );
    assert forall|n: int| 0 <= n < from.len() implies is(n, #[trigger] from[n]) by {
        assert(has_table_below(rules, of, qs, w, to, n));
    }
    assert forall|n: int| 0 <= n < qs.len() implies has_table(w, #[trigger] qs[n], from[n]) by {
        assert(is(n, from[n]));
    }
    if all_happened(rules, of, from) {
        assert forall|n: int| 0 <= n < from.len() implies prepares(
            w.env,
            rules,
            of,
            n,
            #[trigger] from[n],
            #[trigger] to[n],
        ) by {
            assert(is(n, from[n]));
            assert forall|i: int| 0 <= i < from[n].len() implies happened(
                rules,
                of,
                n,
                #[trigger] from[n][i],
            ) by {}
        }
    }
    from
}

/// Whether a row, the hit that it is read as and the same row with the columns belong together.
spec fn is_line(e: Env, rules: Rules, of: Correlation, n: int, a: Tuple, h: Hit, b: Tuple) -> bool {
    &&& b.behind == a.behind
    &&& same_fields(a.row, b.row)
    &&& prepared(e, rules, of, h, b.row)
    &&& is_time(of, h.first)
    &&& is_time(of, h.last)
    &&& h.rule == n
    &&& h.who == Who::Events(a.behind)
    &&& a.behind != Set::<Text>::empty()
}

/// Whether all of the rule at place `n` do.
spec fn are_lines(
    e: Env,
    rules: Rules,
    of: Correlation,
    n: int,
    a: Table,
    h: Seq<Hit>,
    b: Table,
) -> bool {
    &&& a.len() == b.len()
    &&& h.len() == b.len()
    &&& forall|i: int| 0 <= i < b.len() ==> #[trigger] is_line(e, rules, of, n, a[i], h[i], b[i])
}

/// Whether those of each rule do.
spec fn all_lines(
    e: Env,
    rules: Rules,
    of: Correlation,
    a: Seq<Table>,
    h: Seq<Seq<Hit>>,
    b: Seq<Table>,
) -> bool {
    &&& a.len() == b.len()
    &&& h.len() == b.len()
    &&& b.len() == of.rules@.len()
    &&& forall|n: int| 0 <= n < b.len() ==> #[trigger] are_lines(e, rules, of, n, a[n], h[n], b[n])
}

/// Whether the rows of the rule at place `n` are cut and prepared so.
spec fn has_cut(
    e: Env,
    rules: Rules,
    of: Correlation,
    from: Seq<Table>,
    to: Seq<Table>,
    n: int,
    cut: Cut,
) -> bool {
    is_cut(e, rules, of, n, from[n], cut) && prepares_as(e, rules, of, from[n], to[n], cut)
}

/// The rows of one rule, cut and prepared, belong together with their hits.
proof fn lemma_cut_lines(
    e: Env,
    rules: Rules,
    of: Correlation,
    n: int,
    from: Table,
    to: Table,
    cut: Cut,
)
    requires
        is_cut(e, rules, of, n, from, cut),
        prepares_as(e, rules, of, from, to, cut),
        forall|k: int| 0 <= k < from.len() ==> happened(rules, of, n, #[trigger] from[k]),
    ensures
        are_lines(e, rules, of, n, rows_of(from, cut.from), cut.parts, to),
{
    let hits = hits_of(rules, of, n, from);
    let a = rows_of(from, cut.from);
    assert(a.len() == to.len());
    assert forall|i: int| 0 <= i < to.len() implies #[trigger] is_line(
        e,
        rules,
        of,
        n,
        a[i],
        cut.parts[i],
        to[i],
    ) by {
        let k = cut.from[i];
        assert(is_part(e, rules, of, hits[k], cut.parts[i]));
        assert(hits[k] == hit_of(rules, of, n, from[k]));
        assert(happened(rules, of, n, from[k]));
        assert(a[i] == from[k]);
        assert(to[i].behind == from[k].behind);
        assert(prepared(e, rules, of, cut.parts[i], to[i].row));
    }
}

/// The cuts of the rows of all rules, and what they give.
proof fn lemma_cuts(
    e: Env,
    rules: Rules,
    of: Correlation,
    from: Seq<Table>,
    to: Seq<Table>,
) -> (cuts: Seq<Cut>)
    requires
        all_prepare(e, rules, of, from, to),
        all_happened(rules, of, from),
    ensures
        are_cut(e, rules, of, from, cuts),
        all_lines(e, rules, of, cut_rows(from, cuts), cut_hits(cuts), to),
{
    let cuts = Seq::new(
        from.len(),
        |n: int| choose|cut: Cut| #[trigger] has_cut(e, rules, of, from, to, n, cut),
    );
    assert forall|n: int| 0 <= n < from.len() implies has_cut(
        e,
        rules,
        of,
        from,
        to,
        n,
        #[trigger] cuts[n],
    ) by {
        assert(prepares(e, rules, of, n, from[n], to[n]));
        let cut = choose|cut: Cut| #[trigger]
            is_cut(e, rules, of, n, from[n], cut) && prepares_as(
                e,
                rules,
                of,
                from[n],
                to[n],
                cut,
            );
        assert(has_cut(e, rules, of, from, to, n, cut));
    }
    let (a, h) = (cut_rows(from, cuts), cut_hits(cuts));
    assert forall|n: int| 0 <= n < from.len() implies is_cut(
        e,
        rules,
        of,
        n,
        from[n],
        #[trigger] cuts[n],
    ) by {
        assert(has_cut(e, rules, of, from, to, n, cuts[n]));
    }
    assert forall|n: int| 0 <= n < to.len() implies #[trigger] are_lines(
        e,
        rules,
        of,
        n,
        a[n],
        h[n],
        to[n],
    ) by {
        assert(has_cut(e, rules, of, from, to, n, cuts[n]));
        assert forall|k: int| 0 <= k < from[n].len() implies happened(
            rules,
            of,
            n,
            #[trigger] from[n][k],
        ) by {}
        lemma_cut_lines(e, rules, of, n, from[n], to[n], cuts[n]);
        assert(a[n] == rows_of(from[n], cuts[n].from));
        assert(h[n] == cuts[n].parts);
    }
    cuts
}

/// The rows with the columns have the columns of the hits.
proof fn lemma_lined_up(
    e: Env,
    rules: Rules,
    of: Correlation,
    a: Seq<Table>,
    by: Seq<Seq<Hit>>,
    to: Seq<Table>,
)
    requires
        all_lines(e, rules, of, a, by, to),
    ensures
        all_lined_up(e, rules, of, by, to),
{
    assert forall|n: int| 0 <= n < to.len() implies all_prepared(
        e,
        rules,
        of,
        #[trigger] by[n],
        to[n],
    ) by {
        assert(are_lines(e, rules, of, n, a[n], by[n], to[n]));
        assert forall|i: int| 0 <= i < to[n].len() implies {
            &&& prepared(e, rules, of, #[trigger] by[n][i], to[n][i].row)
            &&& is_time(of, by[n][i].first)
            &&& is_time(of, by[n][i].last)
        } by {
            assert(is_line(e, rules, of, n, a[n][i], by[n][i], to[n][i]));
        }
    }
    assert forall|n: int, i: int| 0 <= n < to.len() && 0 <= i < to[n].len() implies {
        &&& (#[trigger] by[n][i]).rule == n
        &&& by[n][i].who == Who::Events(to[n][i].behind)
        &&& to[n][i].behind != Set::<Text>::empty()
    } by {
        assert(are_lines(e, rules, of, n, a[n], by[n], to[n]));
        assert(is_line(e, rules, of, n, a[n][i], by[n][i], to[n][i]));
    }
}

/// Whether two tables have the same events behind their rows, and the same fields in them.
spec fn same_rows(a: Table, b: Table) -> bool {
    &&& a.len() == b.len()
    &&& forall|i: int|
        0 <= i < a.len() ==> (#[trigger] a[i]).behind == (#[trigger] b[i]).behind && same_fields(
            a[i].row,
            b[i].row,
        )
}

/// Tables with as many rows each have as many together.
proof fn lemma_as_many<S, T>(a: Seq<Seq<S>>, b: Seq<Seq<T>>)
    requires
        a.len() == b.len(),
        forall|n: int| 0 <= n < a.len() ==> (#[trigger] a[n]).len() == (#[trigger] b[n]).len(),
    ensures
        a.flatten().len() == b.flatten().len(),
        forall|n: int| 0 <= n <= a.len() ==> #[trigger] off(a, n) == off(b, n),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a.flatten() =~= Seq::<S>::empty());
        assert(b.flatten() =~= Seq::<T>::empty());
        assert(a.take(0) =~= a);
        assert(b.take(0) =~= b);
    } else {
        let m = a.len() - 1;
        let (x, y) = (a.take(m), b.take(m));
        lemma_as_many(x, y);
        assert(x.push(a[m]) =~= a);
        assert(y.push(b[m]) =~= b);
        x.lemma_flatten_push(a[m]);
        y.lemma_flatten_push(b[m]);
        assert forall|n: int| 0 <= n <= a.len() implies #[trigger] off(a, n) == off(b, n) by {
            if n < a.len() {
                assert(a.take(n) =~= x.take(n));
                assert(b.take(n) =~= y.take(n));
                assert(off(x, n) == off(y, n));
            } else {
                assert(a.take(n) =~= a);
                assert(b.take(n) =~= b);
            }
        }
    }
}

/// All rows together with the columns are all rows together, and theirs are the hits.
proof fn lemma_together(
    e: Env,
    rules: Rules,
    of: Correlation,
    mid: Seq<Table>,
    by: Seq<Seq<Hit>>,
    to: Seq<Table>,
)
    requires
        all_lines(e, rules, of, mid, by, to),
    ensures
        same_rows(mid.flatten(), to.flatten()),
        all_prepared(e, rules, of, by.flatten(), to.flatten()),
{
    assert forall|n: int| 0 <= n < mid.len() implies (#[trigger] mid[n]).len() == (
    #[trigger] to[n]).len() by {
        assert(are_lines(e, rules, of, n, mid[n], by[n], to[n]));
    }
    assert forall|n: int| 0 <= n < by.len() implies (#[trigger] by[n]).len() == (
    #[trigger] to[n]).len() by {
        assert(are_lines(e, rules, of, n, mid[n], by[n], to[n]));
    }
    lemma_as_many(mid, to);
    lemma_as_many(by, to);
    let (a, b, h) = (mid.flatten(), to.flatten(), by.flatten());
    assert forall|p: int| 0 <= p < b.len() implies #[trigger] matched(e, rules, of, a, b, h, p) by {
        let (n, i) = lemma_find(to, p);
        assert(are_lines(e, rules, of, n, mid[n], by[n], to[n]));
        assert(off(mid, n) == off(to, n));
        assert(off(by, n) == off(to, n));
        lemma_at(to, n, i);
        lemma_at(mid, n, i);
        lemma_at(by, n, i);
        assert(is_line(e, rules, of, n, mid[n][i], by[n][i], to[n][i]));
    }
    assert forall|p: int| 0 <= p < a.len() implies (#[trigger] a[p]).behind == (
    #[trigger] b[p]).behind && same_fields(a[p].row, b[p].row) by {
        assert(matched(e, rules, of, a, b, h, p));
    }
    assert forall|p: int| 0 <= p < b.len() implies {
        &&& prepared(e, rules, of, #[trigger] h[p], b[p].row)
        &&& is_time(of, h[p].first)
        &&& is_time(of, h[p].last)
    } by {
        assert(matched(e, rules, of, a, b, h, p));
    }
}

/// Whether a row, the same row with the columns and a hit belong together.
spec fn matched(
    e: Env,
    rules: Rules,
    of: Correlation,
    a: Table,
    b: Table,
    h: Seq<Hit>,
    p: int,
) -> bool {
    &&& a[p].behind == b[p].behind
    &&& same_fields(a[p].row, b[p].row)
    &&& prepared(e, rules, of, h[p], b[p].row)
    &&& is_time(of, h[p].first)
    &&& is_time(of, h[p].last)
}

/// The events behind some rows are those behind the same rows with columns.
proof fn lemma_behind(a: Table, b: Table)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]).behind == (#[trigger] b[i]).behind,
    ensures
        behind(a) == behind(b),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_behind(a.drop_last(), b.drop_last());
        assert(a.last().behind == b.last().behind);
    }
}

/// A correlation that looks for events near each other finds what it means.
pub(super) proof fn lemma_near(
    rules: Rules,
    of: Correlation,
    inner: bool,
    qs: Seq<means::Plan>,
    ps: Seq<means::Plan>,
    p: means::Plan,
)
    requires
        looks_near(of),
        all_have_columns(rules, of, qs, ps),
        gives_occurrences(rules, of, inner, ps, p),
    ensures
        correlates(rules, of, inner, qs, p),
{
    assert forall|w: World, at: Scope|
        has_found(rules, of, inner, w, qs, #[trigger] table(w, p, at)) by {
        match table(w, p, at) {
            Err(stop) => lemma_stops(rules, of, qs, ps, w, stop),
            Ok(out) => {
                let to = choose|tabs: Seq<Table>| #[trigger]
                    are_tables(w, ps, tabs) && finds_in(w.env, rules, of, inner, tabs, out);
                let from = lemma_tables_below(rules, of, qs, ps, w, to);
                if all_happened(rules, of, from) {
                    lemma_near_found(w.env, rules, of, inner, from, to, out);
                }
            },
        }
    }
}

/// Whether a table has the occurrences among the rows of some tables, whatever hits these are.
spec fn finds_in(
    e: Env,
    rules: Rules,
    of: Correlation,
    inner: bool,
    tabs: Seq<Table>,
    out: Table,
) -> bool {
    forall|hits: Seq<Seq<Hit>>| #[trigger]
        all_lined_up(e, rules, of, hits, tabs) ==> exists|found: Seq<Seq<int>>| #[trigger]
            is_near_each_other(e, rules, of, inner, tabs.flatten(), hits.flatten(), out, found)
}

/// What is found among the rows with the columns is what the correlation finds.
proof fn lemma_near_found(
    e: Env,
    rules: Rules,
    of: Correlation,
    inner: bool,
    from: Seq<Table>,
    to: Seq<Table>,
    out: Table,
)
    requires
        looks_near(of),
        all_prepare(e, rules, of, from, to),
        all_happened(rules, of, from),
        finds_in(e, rules, of, inner, to, out),
    ensures
        is_found(e, rules, of, inner, from, out),
{
    let cuts = lemma_cuts(e, rules, of, from, to);
    let (mid, by) = (cut_rows(from, cuts), cut_hits(cuts));
    lemma_lined_up(e, rules, of, mid, by, to);
    lemma_together(e, rules, of, mid, by, to);
    assert(all_lined_up(e, rules, of, by, to));
    let (a, b, h) = (mid.flatten(), to.flatten(), by.flatten());
    let found = choose|found: Seq<Seq<int>>| #[trigger]
        is_near_each_other(e, rules, of, inner, b, h, out, found);
    lemma_same_occurrences(e, rules, of, inner, a, b, h, out, found);
    assert(is_near_each_other(e, rules, of, inner, a, h, out, found));
    assert(is_found_in(e, rules, of, inner, a, h, out));
}

/// What was found among the rows with the columns was found among the rows.
proof fn lemma_same_occurrences(
    e: Env,
    rules: Rules,
    of: Correlation,
    inner: bool,
    a: Table,
    b: Table,
    h: Seq<Hit>,
    out: Table,
    found: Seq<Seq<int>>,
)
    requires
        same_rows(a, b),
        h.len() == b.len(),
        is_near_each_other(e, rules, of, inner, b, h, out, found),
    ensures
        is_near_each_other(e, rules, of, inner, a, h, out, found),
{
    assert forall|k: int| 0 <= k < out.len() implies out[k].behind == behind(
        rows_of(a, #[trigger] found[k]),
    ) by {
        let one = found[k];
        assert(super::super::correlated::occurs(e, rules, of, h, one));
        assert forall|i: int| 0 <= i < one.len() implies (#[trigger] rows_of(a, one)[i]).behind == (
        #[trigger] rows_of(b, one)[i]).behind by {
            assert(0 <= one[i] < h.len());
        }
        lemma_behind(rows_of(a, one), rows_of(b, one));
    }
}

/// The tables of some plans together, or where one stops.
proof fn lemma_joined(parts: Seq<Plan>, q: means::Plan) -> (ps: Seq<means::Plan>)
    requires
        parts.len() > 0,
        together(q, parts),
    ensures
        are_plans(parts, ps),
        forall|w: World, at: Scope|
            match #[trigger] table(w, q, at) {
                Err(stop) => one_stops(w, ps, stop),
                Ok(rows) => exists|tabs: Seq<Table>| #[trigger]
                    are_tables(w, ps, tabs) && rows == tabs.flatten(),
            },
{
    if parts.len() == 1 {
        let ps = seq![q];
        assert forall|w: World, at: Scope|
            match #[trigger] table(w, q, at) {
                Err(stop) => one_stops(w, ps, stop),
                Ok(rows) => exists|tabs: Seq<Table>| #[trigger]
                    are_tables(w, ps, tabs) && rows == tabs.flatten(),
            } by {
            assert(ps[0] == q);
            match table(w, ps[0], at) {
                Err(stop) => {},
                Ok(rows) => {
                    let tabs = seq![rows];
                    assert(has_table(w, ps[0], tabs[0]));
                    assert(are_tables(w, ps, tabs));
                    tabs.lemma_flatten_one_element();
                },
            }
        }
        ps
    } else {
        let ps = q->Union_inputs;
        assert forall|n: int| 0 <= n < ps.len() implies says_plan(
            (#[trigger] parts[n]).formal(),
            ps[n],
        ) by {
            assert(says_plan(parts[n].formal(), ps[n]));
        }
        assert forall|w: World, at: Scope|
            match #[trigger] table(w, q, at) {
                Err(stop) => one_stops(w, ps, stop),
                Ok(rows) => exists|tabs: Seq<Table>| #[trigger]
                    are_tables(w, ps, tabs) && rows == tabs.flatten(),
            } by {
            lemma_union_or_stop(w, q, at);
        }
        ps
    }
}

/// What stops one of several stops them all, and nothing else.
proof fn lemma_one_stopped<T>(n: nat, f: spec_fn(int) -> Fate<T>)
    ensures
        each(n, f) matches Err(stop) ==> exists|i: int|
            0 <= i < n && #[trigger] f(i) == Err::<T, Stop>(stop),
    decreases n,
{
    if n > 0 {
        lemma_one_stopped((n - 1) as nat, f);
        if let Err(stop) = each(n, f) {
            assert(f(n - 1) == f(n - 1));
        }
    }
}

/// A union stops only where one of its plans does.
proof fn lemma_union_or_stop(w: World, q: means::Plan, at: Scope)
    requires
        q matches means::Plan::Union { tag, .. } && tag is None,
    ensures
        match table(w, q, at) {
            Err(stop) => one_stops(w, q->Union_inputs, stop),
            Ok(rows) => exists|tabs: Seq<Table>| #[trigger]
                are_tables(w, q->Union_inputs, tabs) && rows == tabs.flatten(),
        },
{
    let ps = q->Union_inputs;
    union_is(w, q, at);
    reveal(tables);
    let f = |i: int|
        if 0 <= i < ps.len() {
            table(w, ps[i], at.part(i as nat))
        } else {
            Ok(Seq::empty())
        };
    assert(tables(w, ps, at) == each(ps.len(), f));
    lemma_each(ps.len(), f);
    lemma_one_stopped(ps.len(), f);
    match each(ps.len(), f) {
        Err(stop) => {
            let i = choose|i: int| 0 <= i < ps.len() && #[trigger] f(i) == Err::<Table, Stop>(stop);
            assert(table(w, ps[i], at.part(i as nat)) == Err::<Table, Stop>(stop));
        },
        Ok(tabs) => {
            assert forall|i: int| 0 <= i < ps.len() implies #[trigger] table(
                w,
                ps[i],
                input_at(at, i as nat),
            ) == Ok::<Table, Stop>(tabs[i]) by {
                assert(f(i) == Ok::<Table, Stop>(tabs[i]));
            }
            lemma_union_rows(w, q, at, tabs);
            assert forall|n: int| 0 <= n < ps.len() implies has_table(
                w,
                #[trigger] ps[n],
                tabs[n],
            ) by {
                assert(table(w, ps[n], input_at(at, n as nat)) == Ok::<Table, Stop>(tabs[n]));
            }
            assert(are_tables(w, ps, tabs));
        },
    }
}

/// Whether a row with numbers is found: it passes, and is of the first element of what is counted.
spec fn is_kept(e: Env, of: Correlation, row: Record, names: Seq<Seq<Text>>) -> bool {
    passes(e, of, row, names) && (counts_values(of) ==> is_first_row(of, row))
}

/// Whether `out` has the rows at the places `kept`, those of `rows` that are.
spec fn keeps_both(
    e: Env,
    of: Correlation,
    rows: Table,
    out: Table,
    kept: Seq<int>,
    names: Seq<Seq<Text>>,
) -> bool {
    &&& kept.no_duplicates()
    &&& kept.len() == out.len()
    &&& forall|j: int| #[trigger]
        kept.contains(j) <==> 0 <= j < rows.len() && is_kept(e, of, rows[j].row, names)
    &&& forall|k: int| 0 <= k < out.len() ==> #[trigger] out[k] == rows[kept[k]]
}

/// Of the rows that pass, those of a first element.
proof fn lemma_kept_twice(
    e: Env,
    of: Correlation,
    rows: Table,
    passed: Table,
    out: Table,
    a: Seq<int>,
    b: Seq<int>,
    names: Seq<Seq<Text>>,
) -> (kept: Seq<int>)
    requires
        counts_values(of),
        keeps(e, of, rows, passed, a, names),
        keeps_first(of, passed, out, b),
    ensures
        keeps_both(e, of, rows, out, kept, names),
{
    let kept = b.map_values(|k: int| a[k]);
    assert forall|k: int| 0 <= k < b.len() implies 0 <= #[trigger] b[k] < a.len() && is_first_row(
        of,
        passed[b[k]].row,
    ) by {
        assert(b.contains(b[k]));
    }
    assert forall|j: int| #[trigger] kept.contains(j) <==> 0 <= j < rows.len() && is_kept(
        e,
        of,
        rows[j].row,
        names,
    ) by {
        if kept.contains(j) {
            let k = choose|k: int| 0 <= k < kept.len() && kept[k] == j;
            assert(a.contains(a[b[k]]));
            assert(passed[b[k]] == rows[a[b[k]]]);
        }
        if 0 <= j < rows.len() && is_kept(e, of, rows[j].row, names) {
            assert(a.contains(j));
            let m = choose|m: int| 0 <= m < a.len() && a[m] == j;
            assert(passed[m] == rows[a[m]]);
            assert(b.contains(m));
            let k = choose|k: int| 0 <= k < b.len() && b[k] == m;
            assert(kept[k] == j);
        }
    }
    assert forall|k: int| 0 <= k < out.len() implies #[trigger] out[k] == rows[kept[k]] by {
        assert(out[k] == passed[b[k]]);
        assert(passed[b[k]] == rows[a[b[k]]]);
    }
    kept
}

/// The columns that number the elements have numbers in the rows that pass, and say which hits are
/// of a first element.
proof fn lemma_numbered(
    e: Env,
    rules: Rules,
    of: Correlation,
    inner: bool,
    hits: Seq<Hit>,
    b: Table,
    with: Table,
    which: Seq<int>,
    names: Seq<Seq<Text>>,
)
    requires
        counts_values(of),
        all_prepared(e, rules, of, hits, b),
        has_all_numbers(e, rules, of, inner, hits, b, with, which, names),
    ensures
        forall|j: int|
            0 <= j < with.len() ==> is_numbered(of, (#[trigger] with[j]).row) && (is_first_row(
                of,
                with[j].row,
            ) <==> is_first_part(of, hits[which[j]])),
{
    assert forall|j: int| 0 <= j < with.len() implies is_numbered(of, (#[trigger] with[j]).row) && (
    is_first_row(of, with[j].row) <==> is_first_part(of, hits[which[j]])) by {
        let i = which[j];
        assert(which.contains(i));
        assert(prepared(e, rules, of, hits[i], b[i].row));
        assert(same_but_made(b[i].row, with[j].row));
        assert forall|k: int| 0 <= k < fields_of(of).len() implies seen(
            with[j].row,
            nth_column((#[trigger] fields_of(of)[k]).text@),
        ) == Value::Int((hits[i].counted)(fields_of(of)[k].text@)) by {
            let name = nth_column(fields_of(of)[k].text@);
            assert(!is_made(name)) by {
                reveal_strlit("sigma::");
                reveal_strlit("sigma:nth::");
                assert(name[6] == 'n');
                if "sigma::"@.is_prefix_of(name) {
                    assert("sigma::"@[6] == name.subrange(0, 7)[6]);
                }
            }
            assert(seen(b[i].row, name) == seen(with[j].row, name));
        }
    }
}

/// The condition holds at the hit of a row that is kept.
proof fn lemma_count_kept(
    e: Env,
    rules: Rules,
    of: Correlation,
    inner: bool,
    b: Table,
    hits: Seq<Hit>,
    with: Table,
    which: Seq<int>,
    names: Seq<Seq<Text>>,
    j: int,
)
    requires
        has_all_numbers(e, rules, of, inner, hits, b, with, which, names),
        hits.len() == b.len(),
        0 <= j < with.len(),
        is_kept(e, of, with[j].row, names),
        counts_values(of) ==> (is_first_row(of, with[j].row) <==> is_first_part(
            of,
            hits[which[j]],
        )),
    ensures
        0 <= which[j] < hits.len(),
        exists|order: Seq<int>| #[trigger]
            read_for(e, rules, of, hits, which[j], order) && holds_at(
                e,
                rules,
                of,
                hits,
                which[j],
                order,
            ),
{
    let i = which[j];
    assert(which.contains(i));
    assert(has_numbers(e, rules, of, hits, i, with[j].row, names));
    assert(is_first_part(of, hits[i]));
    lemma_holds(e, rules, of, hits, i, with[j].row, names);
}

/// The condition does not hold at a hit whose rows are all left out.
proof fn lemma_count_other(
    e: Env,
    rules: Rules,
    of: Correlation,
    inner: bool,
    b: Table,
    hits: Seq<Hit>,
    with: Table,
    which: Seq<int>,
    names: Seq<Seq<Text>>,
    i: int,
)
    requires
        has_all_numbers(e, rules, of, inner, hits, b, with, which, names),
        hits.len() == b.len(),
        0 <= i < hits.len(),
        forall|j: int|
            0 <= j < with.len() && #[trigger] which[j] == i ==> !is_kept(
                e,
                of,
                with[j].row,
                names,
            ),
        counts_values(of) ==> forall|j: int|
            0 <= j < with.len() ==> (is_first_row(of, (#[trigger] with[j]).row) <==> is_first_part(
                of,
                hits[which[j]],
            )),
    ensures
        exists|order: Seq<int>| #[trigger]
            read_for(e, rules, of, hits, i, order) && !holds_at(e, rules, of, hits, i, order),
{
    if is_grouped(e, rules, of, hits[i]) && is_first_part(of, hits[i]) {
        assert(which.contains(i));
        let j = choose|j: int| 0 <= j < which.len() && which[j] == i;
        assert(which[j] == i);
        assert(has_numbers(e, rules, of, hits, i, with[j].row, names));
        lemma_holds(e, rules, of, hits, i, with[j].row, names);
        assert(!is_kept(e, of, with[j].row, names));
        assert(!passes(e, of, with[j].row, names));
    } else {
        let order = lemma_some_order(e, rules, of, hits, i, hits.len());
        assert forall|j: int| #[trigger] order.contains(j) <==> counted_for(
            e,
            rules,
            of,
            hits,
            i,
            j,
        ) by {}
        assert(read_for(e, rules, of, hits, i, order));
    }
}

/// Some order of those below `n` that are counted for one.
proof fn lemma_some_order(
    e: Env,
    rules: Rules,
    of: Correlation,
    hits: Seq<Hit>,
    i: int,
    n: nat,
) -> (order: Seq<int>)
    ensures
        order.no_duplicates(),
        forall|j: int| #[trigger]
            order.contains(j) <==> 0 <= j < n && counted_for(e, rules, of, hits, i, j),
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        let less = lemma_some_order(e, rules, of, hits, i, (n - 1) as nat);
        let last = n - 1;
        if counted_for(e, rules, of, hits, i, last) {
            let order = less.push(last);
            assert(!less.contains(last));
            assert forall|j: int| #[trigger]
                order.contains(j) <==> 0 <= j < n && counted_for(e, rules, of, hits, i, j) by {
                if order.contains(j) {
                    let k = choose|k: int| 0 <= k < order.len() && order[k] == j;
                    if k < less.len() {
                        assert(less[k] == j);
                        assert(less.contains(j));
                    }
                }
                if less.contains(j) {
                    let k = choose|k: int| 0 <= k < less.len() && less[k] == j;
                    assert(order[k] == j);
                }
                if j == last {
                    assert(order[less.len() as int] == j);
                }
            }
            assert forall|x: int, y: int|
                0 <= x < order.len() && 0 <= y < order.len() && x != y implies order[x]
                != order[y] by {
                if x < less.len() {
                    assert(less.contains(less[x]));
                }
                if y < less.len() {
                    assert(less.contains(less[y]));
                }
            }
            order
        } else {
            less
        }
    }
}

/// The hits at which the condition holds: the rows with numbers that pass.
proof fn lemma_counts(
    e: Env,
    rules: Rules,
    of: Correlation,
    inner: bool,
    a: Table,
    b: Table,
    hits: Seq<Hit>,
    with: Table,
    which: Seq<int>,
    out: Table,
    kept: Seq<int>,
    names: Seq<Seq<Text>>,
)
    requires
        same_rows(a, b),
        all_prepared(e, rules, of, hits, b),
        has_all_numbers(e, rules, of, inner, hits, b, with, which, names),
        keeps_both(e, of, with, out, kept, names),
    ensures
        exists|found: Seq<int>| #[trigger] is_counted(e, rules, of, inner, a, hits, out, found),
{
    let found = kept.map_values(|j: int| which[j]);
    if counts_values(of) {
        lemma_numbered(e, rules, of, inner, hits, b, with, which, names);
    }
    assert forall|k: int| 0 <= k < kept.len() implies 0 <= #[trigger] kept[k] < with.len() by {
        assert(kept.contains(kept[k]));
    }
    assert forall|k: int, l: int| 0 <= k < l < found.len() implies found[k] != found[l] by {
        assert(kept[k] != kept[l]);
        assert(which[kept[k]] != which[kept[l]]);
    }
    assert(found.no_duplicates());
    assert forall|i: int| #[trigger] found.contains(i) implies 0 <= i < hits.len() && exists|
        order: Seq<int>,
    | #[trigger]
        read_for(e, rules, of, hits, i, order) && holds_at(e, rules, of, hits, i, order) by {
        let k = choose|k: int| 0 <= k < found.len() && found[k] == i;
        let j = kept[k];
        assert(kept.contains(j));
        assert(which[j] == i);
        lemma_count_kept(e, rules, of, inner, b, hits, with, which, names, j);
    }
    assert forall|i: int| 0 <= i < hits.len() && !(#[trigger] found.contains(i)) implies exists|
        order: Seq<int>,
    | #[trigger]
        read_for(e, rules, of, hits, i, order) && !holds_at(e, rules, of, hits, i, order) by {
        assert forall|j: int| 0 <= j < with.len() && #[trigger] which[j] == i implies !is_kept(
            e,
            of,
            with[j].row,
            names,
        ) by {
            if is_kept(e, of, with[j].row, names) {
                assert(kept.contains(j));
                let k = choose|k: int| 0 <= k < kept.len() && kept[k] == j;
                assert(found[k] == i);
            }
        }
        lemma_count_other(e, rules, of, inner, b, hits, with, which, names, i);
    }
    assert(counts(e, rules, of, hits, found));
    lemma_count_rows(e, rules, of, inner, a, b, hits, with, which, out, kept, names, found);
    assert(is_counted(e, rules, of, inner, a, hits, out, found));
}

/// The rows that are kept are those of the hits, with their events and fields.
proof fn lemma_count_rows(
    e: Env,
    rules: Rules,
    of: Correlation,
    inner: bool,
    a: Table,
    b: Table,
    hits: Seq<Hit>,
    with: Table,
    which: Seq<int>,
    out: Table,
    kept: Seq<int>,
    names: Seq<Seq<Text>>,
    found: Seq<int>,
)
    requires
        same_rows(a, b),
        has_all_numbers(e, rules, of, inner, hits, b, with, which, names),
        keeps_both(e, of, with, out, kept, names),
        found == kept.map_values(|j: int| which[j]),
    ensures
        forall|k: int|
            0 <= k < out.len() ==> {
                let i = #[trigger] found[k];
                &&& out[k].behind == a[i].behind
                &&& opentide_semantics::value::in_order(out[k].row)
                &&& same_fields(a[i].row, out[k].row)
                &&& inner ==> super::says::is_marked(e, rules, of, hits, i, out[k].row)
            },
{
    assert forall|k: int| 0 <= k < out.len() implies {
        let i = #[trigger] found[k];
        &&& out[k].behind == a[i].behind
        &&& opentide_semantics::value::in_order(out[k].row)
        &&& same_fields(a[i].row, out[k].row)
        &&& inner ==> super::says::is_marked(e, rules, of, hits, i, out[k].row)
    } by {
        let j = kept[k];
        assert(kept.contains(j));
        let i = which[j];
        assert(out[k] == with[j]);
        assert(which.contains(i));
        assert(a[i].behind == b[i].behind);
        assert forall|name: Text| !is_own(name) implies #[trigger] seen(a[i].row, name)
            == seen(out[k].row, name) by {
            lemma_own(name);
            assert(seen(a[i].row, name) == seen(b[i].row, name));
            assert(seen(b[i].row, name) == seen(with[j].row, name));
        }
    }
}

/// A field is no column of a window either.
proof fn lemma_own(name: Text)
    ensures
        is_made(name) ==> is_own(name),
{
    if is_made(name) {
        reveal_strlit("sigma:");
        reveal_strlit("sigma::");
        assert("sigma:"@ =~= name.subrange(0, 6)) by {
            assert("sigma::"@ == name.subrange(0, 7));
            assert forall|i: int| 0 <= i < 6 implies "sigma:"@[i] == #[trigger] name[i] by {
                assert("sigma::"@[i] == name.subrange(0, 7)[i]);
            }
        }
    }
}

/// A row with the numbers of a hit passes exactly where the condition holds at the hit.
proof fn lemma_holds(
    e: Env,
    rules: Rules,
    of: Correlation,
    hits: Seq<Hit>,
    i: int,
    row: Record,
    names: Seq<Seq<Text>>,
)
    requires
        has_numbers(e, rules, of, hits, i, row, names),
        is_grouped(e, rules, of, hits[i]),
        is_first_part(of, hits[i]),
    ensures
        exists|order: Seq<int>| #[trigger]
            read_for(e, rules, of, hits, i, order) && (holds_at(e, rules, of, hits, i, order)
                <==> passes(e, of, row, names)),
{
    let read = names[reading(e, of)];
    let order = choose|order: Seq<int>| #[trigger]
        read_for(e, rules, of, hits, i, order) && {
            let all = numbers(e, rules, of, hits, order);
            &&& all.len() == read.len()
            &&& forall|k: int|
                0 <= k < read.len() ==> seen(row, read_column(e, #[trigger] read[k])) == all[k]
                    && super::says::is_a_number(all[k])
        };
    let all = numbers(e, rules, of, hits, order);
    if passes(e, of, row, names) {
        assert forall|k: int| 0 <= k < all.len() implies meets_all(
            #[trigger] all[k],
            of.condition->0,
        ) by {
            assert(seen(row, read_column(e, read[k])) == all[k]);
        }
    }
    if holds_at(e, rules, of, hits, i, order) {
        assert forall|k: int| 0 <= k < read.len() implies meets_all(
            seen(row, read_column(e, #[trigger] read[k])),
            of.condition->0,
        ) by {
            assert(meets_all(all[k], of.condition->0));
        }
    }
}

/// The numbers of the rows can be compared.
proof fn lemma_can_compare(
    e: Env,
    rules: Rules,
    of: Correlation,
    inner: bool,
    hits: Seq<Hit>,
    b: Table,
    with: Table,
    which: Seq<int>,
    names: Seq<Seq<Text>>,
)
    requires
        has_all_numbers(e, rules, of, inner, hits, b, with, which, names),
    ensures
        forall|j: int| 0 <= j < with.len() ==> can_compare(e, of, (#[trigger] with[j]).row, names),
{
    assert forall|j: int| 0 <= j < with.len() implies can_compare(
        e,
        of,
        (#[trigger] with[j]).row,
        names,
    ) by {
        let i = which[j];
        assert(has_numbers(e, rules, of, hits, i, with[j].row, names));
    }
}

/// A correlation that counts finds what it means.
pub(super) proof fn lemma_counting(
    rules: Rules,
    of: Correlation,
    inner: bool,
    inputs: Seq<Plan>,
    steps: Seq<Plan>,
    joined: means::Plan,
    read: means::Plan,
    with: means::Plan,
    passed: means::Plan,
    p: means::Plan,
    names: Seq<Seq<Text>>,
) -> (qs: Seq<means::Plan>)
    requires
        !looks_near(of),
        steps.len() > 0,
        all_give_columns(rules, of, inputs, steps),
        together(joined, steps),
        reads_once(rules, of, joined, read),
        gives_numbers(rules, of, inner, read, with, names),
        gives_what_passes(of, with, passed, names),
        if counts_values(of) {
            gives_firsts(of, passed, p)
        } else {
            passed == p
        },
    ensures
        are_plans(inputs, qs),
        correlates(rules, of, inner, qs, p),
{
    let ps = lemma_joined(steps, joined);
    let qs = lemma_below(rules, of, inputs, steps, ps);
    assert forall|w: World, at: Scope|
        has_found(rules, of, inner, w, qs, #[trigger] table(w, p, at)) by {
        lemma_counted_at(rules, of, inner, qs, ps, joined, read, with, passed, p, names, w, at);
    }
    qs
}

/// The same in one world, at one place.
proof fn lemma_counted_at(
    rules: Rules,
    of: Correlation,
    inner: bool,
    qs: Seq<means::Plan>,
    ps: Seq<means::Plan>,
    joined: means::Plan,
    read: means::Plan,
    with: means::Plan,
    passed: means::Plan,
    p: means::Plan,
    names: Seq<Seq<Text>>,
    w: World,
    at: Scope,
)
    requires
        !looks_near(of),
        all_have_columns(rules, of, qs, ps),
        forall|w: World, at: Scope|
            match #[trigger] table(w, joined, at) {
                Err(stop) => one_stops(w, ps, stop),
                Ok(rows) => exists|tabs: Seq<Table>| #[trigger]
                    are_tables(w, ps, tabs) && rows == tabs.flatten(),
            },
        reads_once(rules, of, joined, read),
        gives_numbers(rules, of, inner, read, with, names),
        gives_what_passes(of, with, passed, names),
        if counts_values(of) {
            gives_firsts(of, passed, p)
        } else {
            passed == p
        },
    ensures
        has_found(rules, of, inner, w, qs, table(w, p, at)),
{
    let e = w.env;
    let there = if counts_values(of) {
        assert(has_firsts(of, w, passed, table(w, p, at)));
        choose|there: Scope|
            match #[trigger] table(w, passed, there) {
                Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
                Ok(rows) => (forall|i: int|
                    0 <= i < rows.len() ==> is_numbered(of, (#[trigger] rows[i]).row)) ==> (table(
                    w,
                    p,
                    at,
                ) matches Ok(out) && exists|kept: Seq<int>| #[trigger]
                    keeps_first(of, rows, out, kept)),
            }
    } else {
        at
    };
    let through = table(w, passed, there);
    assert(has_what_passes(of, w, with, through, names));
    let below = choose|below: Scope|
        match #[trigger] table(w, with, below) {
            Err(stop) => through == Err::<Table, Stop>(stop),
            Ok(rows) => (forall|i: int|
                0 <= i < rows.len() ==> can_compare(e, of, (#[trigger] rows[i]).row, names)) ==> (
            through matches Ok(out) && exists|kept: Seq<int>| #[trigger]
                keeps(e, of, rows, out, kept, names)),
        };
    let numbered = table(w, with, below);
    assert(has_the_numbers(rules, of, inner, w, read, numbered, names));
    let here = choose|here: Scope|
        match #[trigger] table(w, read, here) {
            Err(stop) => numbered == Err::<Table, Stop>(stop),
            Ok(rows) => numbered matches Ok(out) && forall|hits: Seq<Hit>| #[trigger]
                all_prepared(e, rules, of, hits, rows) ==> exists|which: Seq<int>| #[trigger]
                    has_all_numbers(e, rules, of, inner, hits, rows, out, which, names),
        };
    let left_over = table(w, read, here);
    assert(has_once(rules, of, w, joined, left_over));
    let under = choose|under: Scope|
        match #[trigger] table(w, joined, under) {
            Err(stop) => left_over == Err::<Table, Stop>(stop),
            Ok(rows) => left_over matches Ok(out) && exists|left: Seq<int>| #[trigger]
                are_read(once(e, rules, of), rows.len(), same_rows_of(of, rows), left) && out
                    == rows_of(rows, left),
        };
    match table(w, joined, under) {
        Err(stop) => lemma_stops(rules, of, qs, ps, w, stop),
        Ok(all) => {
            let to = choose|tabs: Seq<Table>| #[trigger]
                are_tables(w, ps, tabs) && all == tabs.flatten();
            let from = lemma_tables_below(rules, of, qs, ps, w, to);
            if all_happened(rules, of, from) {
                let cuts = lemma_cuts(e, rules, of, from, to);
                let (mid, by) = (cut_rows(from, cuts), cut_hits(cuts));
                lemma_together(e, rules, of, mid, by, to);
                let every = by.flatten();
                let left = choose|left: Seq<int>| #[trigger]
                    are_read(once(e, rules, of), all.len(), same_rows_of(of, all), left)
                        && left_over->Ok_0 == rows_of(all, left);
                lemma_some_together(e, rules, of, mid.flatten(), all, every, left);
                let (a, b, h) = (
                    rows_of(mid.flatten(), left),
                    rows_of(all, left),
                    some_of(every, left),
                );
                let rows = numbered->Ok_0;
                let which = choose|which: Seq<int>| #[trigger]
                    has_all_numbers(e, rules, of, inner, h, b, rows, which, names);
                lemma_can_compare(e, rules, of, inner, h, b, rows, which, names);
                let some = through->Ok_0;
                let first = choose|kept: Seq<int>| #[trigger] keeps(e, of, rows, some, kept, names);
                let kept = if counts_values(of) {
                    lemma_numbered(e, rules, of, inner, h, b, rows, which, names);
                    assert forall|i: int| 0 <= i < some.len() implies is_numbered(
                        of,
                        (#[trigger] some[i]).row,
                    ) by {
                        assert(first.contains(first[i]));
                        assert(some[i] == rows[first[i]]);
                    }
                    let then = choose|kept: Seq<int>| #[trigger]
                        keeps_first(of, some, table(w, p, at)->Ok_0, kept);
                    lemma_kept_twice(e, of, rows, some, table(w, p, at)->Ok_0, first, then, names)
                } else {
                    first
                };
                let out = table(w, p, at)->Ok_0;
                assert(keeps_both(e, of, rows, out, kept, names));
                lemma_counts(e, rules, of, inner, a, b, h, rows, which, out, kept, names);
                assert(is_counted_in(e, rules, of, inner, a, h, out));
                assert(is_found_in(e, rules, of, inner, mid.flatten(), every, out));
                assert(is_found(e, rules, of, inner, from, out));
            }
        },
    }
}

/// Two rows with the columns of their hits have the same where the hits give it.
proof fn lemma_same_pair(
    e: Env,
    rules: Rules,
    of: Correlation,
    x: Record,
    y: Record,
    a: Hit,
    b: Hit,
)
    requires
        prepared(e, rules, of, a, x),
        prepared(e, rules, of, b, y),
        of.kind->0.text@ != "value_count"@,
    ensures
        have_the_same(of, x, y) == give_the_same(e, rules, of, a, b),
{
    assert forall|k: int| 0 <= k < of.group_by@.len() implies same_under(
        by_column((#[trigger] of.group_by@[k]).text@),
        x,
        y,
    ) == one_value(
        as_key(e, rules, of, of.group_by@[k], a),
        as_key(e, rules, of, of.group_by@[k], b),
    ) by {
        lemma_key_text(e, rules, of, of.group_by@[k], a);
        lemma_key_text(e, rules, of, of.group_by@[k], b);
        lemma_held(
            as_key(e, rules, of, of.group_by@[k], a),
            as_key(e, rules, of, of.group_by@[k], b),
        );
    }
    assert forall|k: int| 0 <= k < fields_of(of).len() implies same_under(
        value_column((#[trigger] fields_of(of)[k]).text@),
        x,
        y,
    ) == one_value(
        as_a_number(e, under(rules, of, fields_of(of)[k], a)),
        as_a_number(e, under(rules, of, fields_of(of)[k], b)),
    ) by {
        lemma_as_a_number(e, under(rules, of, fields_of(of)[k], a));
        lemma_as_a_number(e, under(rules, of, fields_of(of)[k], b));
        lemma_held(
            as_a_number(e, under(rules, of, fields_of(of)[k], a)),
            as_a_number(e, under(rules, of, fields_of(of)[k], b)),
        );
    }
}

/// Two rows have the same where their hits give it.
proof fn lemma_same_hits(e: Env, rules: Rules, of: Correlation, b: Table, h: Seq<Hit>)
    requires
        all_prepared(e, rules, of, h, b),
        once(e, rules, of),
    ensures
        forall|i: int, j: int|
            0 <= i < h.len() && 0 <= j < h.len() ==> #[trigger] same_rows_of(of, b)(i, j)
                == same_hits(e, rules, of, h)(i, j),
{
    assert(of.kind->0.text@ != "value_count"@) by {
        reveal_strlit("value_count");
        reveal_strlit("value_sum");
        reveal_strlit("value_avg");
        reveal_strlit("value_median");
        reveal_strlit("value_percentile");
    }
    assert forall|i: int, j: int|
        0 <= i < h.len() && 0 <= j < h.len() implies #[trigger] same_rows_of(of, b)(i, j)
        == same_hits(e, rules, of, h)(i, j) by {
        assert(prepared(e, rules, of, h[i], b[i].row));
        assert(prepared(e, rules, of, h[j], b[j].row));
        lemma_same_pair(e, rules, of, b[i].row, b[j].row, h[i], h[j]);
    }
}

/// Two values that are no lists are one where they are it in a list.
proof fn lemma_held(a: Value, b: Value)
    requires
        !(a is List),
        !(b is List),
    ensures
        one_value(held(a), held(b)) == one_value(a, b),
{
    reveal_with_fuel(Seq::filter, 3);
    assert(seq![a].drop_last() =~= Seq::empty());
    assert(seq![b].drop_last() =~= Seq::empty());
    reveal_with_fuel(key, 3);
}

/// Some of the rows, by their places, are together with the hits at those places.
proof fn lemma_some_together(
    e: Env,
    rules: Rules,
    of: Correlation,
    a: Table,
    b: Table,
    h: Seq<Hit>,
    left: Seq<int>,
)
    requires
        same_rows(a, b),
        all_prepared(e, rules, of, h, b),
        are_read(once(e, rules, of), b.len(), same_rows_of(of, b), left),
    ensures
        are_read(once(e, rules, of), h.len(), same_hits(e, rules, of, h), left),
        same_rows(rows_of(a, left), rows_of(b, left)),
        all_prepared(e, rules, of, some_of(h, left), rows_of(b, left)),
{
    if once(e, rules, of) {
        lemma_same_hits(e, rules, of, b, h);
        let (rows, hits) = (same_rows_of(of, b), same_hits(e, rules, of, h));
        assert forall|i: int| 0 <= i < h.len() implies #[trigger] left.contains(i) || has_same(
            hits,
            left,
            i,
        ) by {
            if !left.contains(i) {
                assert(has_same(rows, left, i));
                let k = choose|k: int| 0 <= k < left.len() && rows(i, #[trigger] left[k]);
                assert(hits(i, left[k]));
            }
        }
        assert forall|k: int, l: int| 0 <= k < l < left.len() implies !hits(
            #[trigger] left[k],
            #[trigger] left[l],
        ) by {
            assert(!rows(left[k], left[l]));
        }
    }
    assert forall|k: int| 0 <= k < left.len() implies {
        &&& prepared(
            e,
            rules,
            of,
            #[trigger] some_of(h, left)[k],
            rows_of(b, left)[k].row,
        )
        &&& is_time(of, some_of(h, left)[k].first)
        &&& is_time(of, some_of(h, left)[k].last)
    } by {
        let i = left[k];
        assert(prepared(e, rules, of, h[i], b[i].row));
    }
    assert forall|k: int| 0 <= k < left.len() implies (#[trigger] rows_of(a, left)[k]).behind == (
    #[trigger] rows_of(b, left)[k]).behind && same_fields(
        rows_of(a, left)[k].row,
        rows_of(b, left)[k].row,
    ) by {
        let i = left[k];
        assert(a[i].behind == b[i].behind && same_fields(a[i].row, b[i].row));
    }
}

} // verus!
