//! The induction of lineage: what a plan gives in two worlds whose sources
//! give the same in the columns that are asked of them.

use vstd::prelude::*;

use crate::demand::Columns;
#[cfg(verus_keep_ghost)]
use crate::demand::{asks, near};
use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::equation::*;
#[cfg(verus_keep_ghost)]
use crate::groups_near::{agg_names, group_rows};
#[cfg(verus_keep_ghost)]
use crate::heeds::all_heed;
#[cfg(verus_keep_ghost)]
use crate::joins_near::join_rows;
#[cfg(verus_keep_ghost)]
use crate::lineage::*;
use crate::meaning::World;
#[cfg(verus_keep_ghost)]
use crate::meaning::*;
use crate::module::*;
#[cfg(verus_keep_ghost)]
use crate::near::{lemma_pred, lemma_term};
#[cfg(verus_keep_ghost)]
use crate::nodes;
#[cfg(verus_keep_ghost)]
use crate::nodes_near::*;
#[cfg(verus_keep_ghost)]
use crate::owned::*;
#[cfg(verus_keep_ghost)]
use crate::part::*;
use crate::part::{Part, Parts};
#[cfg(verus_keep_ghost)]
use crate::reading::*;
#[cfg(verus_keep_ghost)]
use crate::sequence::sequence;
#[cfg(verus_keep_ghost)]
use crate::smaller::*;
use crate::value::*;
#[cfg(verus_keep_ghost)]
use crate::windows_near::window_rows;
use crate::words::*;

verus! {

/// Whether a part of a plan, if it is an input or a step, gives the same in
/// what the plan asks of it.
pub open spec fn input_near(
    w: World,
    v: World,
    p: Plan,
    columns: Columns,
    i: int,
    at: Scope,
) -> bool {
    0 <= i < parts(Part::Plan(p)).len() ==> match parts(Part::Plan(p))[i].0 {
        Part::Plan(q) => fates_near(
            table(w, q, at),
            table(v, q, at),
            need(Part::Plan(p), i, columns),
        ),
        Part::Step(s) => step(w, s, at) == step(v, s, at),
        _ => true,
    }
}

/// Whether every one of them does.
pub open spec fn inputs_near(w: World, v: World, p: Plan, columns: Columns) -> bool {
    forall|i: int, at: Scope| #[trigger] input_near(w, v, p, columns, i, at)
}

/// What a proof about a node starts from.
pub open spec fn ready(w: World, v: World, p: Plan, columns: Columns) -> bool {
    &&& differ_in_events(w, v)
    &&& same_parts(w, v, parts(Part::Plan(p)))
    &&& every_heeds(w, parts(Part::Plan(p)))
    &&& inputs_near(w, v, p, columns)
}

/// Whether every term and predicate of these reads what it asks for alone.
pub closed spec fn every_heeds(w: World, of: Parts) -> bool {
    forall|i: int| 0 <= i < of.len() ==> part_heeds(w, (#[trigger] of[i]).0)
}

/// So a node reads what its terms ask for alone.
proof fn ready_heeds(w: World, v: World, p: Plan, columns: Columns)
    requires
        ready(w, v, p, columns),
    ensures
        parts_heed(w, parts(Part::Plan(p)), own_asks(p)),
{
    hide(part_heeds);
    hide(asks);
    hide(inputs_near);
    hide(same_parts);
    let of = parts(Part::Plan(p));
    lemma_parts_heed(w, of);
    heed_more(w, of, own_of(of, None), own_asks(p));
}

/// Keys read what their terms ask for.
proof fn keyed_heed(w: World, k: Keyed, columns: Columns)
    requires
        parts_heed(w, some_terms(k.terms), columns),
    ensures
        all_heed(keyed(w, k).terms, columns),
{
    reveal(keyed);
    reveal(reads);
    reads_heed(w, k.terms, columns);
}

/// Aggregates keep their names.
proof fn names_same(w: World, of: Seq<Aggregate>)
    ensures
        agg_names(aggs(w, of)) == names_of_aggs(of),
{
    reveal(aggs);
    reveal(agg);
    let made = aggs(w, of);
    assert forall|i: int| 0 <= i < of.len() implies (#[trigger] made[i]).agg == of[i] by {}
    assert forall|c: Text| names_of_aggs(of).contains(c) implies agg_names(made).contains(c) by {
        let i = choose|i: int| 0 <= i < of.len() && (#[trigger] of[i]).name == c;
        assert(made[i].agg.name == c);
    }
    assert(agg_names(made) =~= names_of_aggs(of));
}

/// Tables that are near one by one, or stopped alike.
proof fn some_tables_near(w: World, v: World, of: Seq<Plan>, at: Scope, columns: Columns)
    requires
        forall|i: int|
            0 <= i < of.len() ==> fates_near(
                table(w, #[trigger] of[i], at.part(i as nat)),
                table(v, of[i], at.part(i as nat)),
                columns,
            ),
    ensures
        match (tables(w, of, at), tables(v, of, at)) {
            (Ok(a), Ok(b)) => a.len() == b.len() && forall|i: int|
                0 <= i < a.len() ==> tables_near(#[trigger] a[i], b[i], columns),
            (Err(a), Err(b)) => a == b,
            _ => false,
        },
{
    hide(tables_near);
    reveal(tables);
    reveal(table);
    let give = |w: World, i: int|
        if 0 <= i < of.len() {
            table(w, of[i], at.part(i as nat))
        } else {
            Ok(Seq::empty())
        };
    let f = |i: int| give(w, i);
    let g = |i: int| give(v, i);
    each_near(of.len(), f, g, columns);
    broadcast use each_same;

    assert(tables(w, of, at) == each(of.len(), f));
    assert(tables(v, of, at) == each(of.len(), g));
}

/// `each` of tables that are.
proof fn each_near(
    n: nat,
    f: spec_fn(int) -> Fate<Table>,
    g: spec_fn(int) -> Fate<Table>,
    columns: Columns,
)
    requires
        forall|i: int| 0 <= i < n ==> fates_near(#[trigger] f(i), g(i), columns),
    ensures
        match (each(n, f), each(n, g)) {
            (Ok(a), Ok(b)) => a.len() == n && b.len() == n && forall|i: int|
                0 <= i < n ==> tables_near(#[trigger] a[i], b[i], columns),
            (Err(a), Err(b)) => a == b,
            _ => false,
        },
    decreases n,
{
    hide(tables_near);
    if n > 0 {
        each_near((n - 1) as nat, f, g, columns);
        assert(fates_near(f(n - 1), g(n - 1), columns));
    }
}

/// The same in every column is the same.
proof fn lemma_full(a: Fate<Table>, b: Fate<Table>)
    requires
        fates_near(a, b, Columns::all()),
    ensures
        a == b,
{
    if let (Ok(s), Ok(t)) = (a, b) {
        assert forall|i: int| 0 <= i < s.len() implies s[i] == t[i] by {
            assert(near(s[i].row, t[i].row, Columns::all()));
        }
        assert(s =~= t);
    }
}

/// What is the same is so in any columns.
proof fn lemma_alike(a: Fate<Table>, columns: Columns)
    ensures
        fates_near(a, a, columns),
{
}

/// An input that is asked for every column gives the same.
proof fn whole_input(w: World, v: World, p: Plan, columns: Columns, i: int, q: Plan, at: Scope)
    requires
        ready(w, v, p, columns),
        0 <= i < parts(Part::Plan(p)).len(),
        parts(Part::Plan(p))[i].0 == Part::Plan(q),
        need(Part::Plan(p), i, columns) == Columns::all(),
    ensures
        table(w, q, at) == table(v, q, at),
{
    hide(need);
    hide(fates_near);
    hide(same_parts);
    assert(input_near(w, v, p, columns, i, at));
    assert(fates_near(table(w, q, at), table(v, q, at), Columns::all()));
    lemma_full(table(w, q, at), table(v, q, at));
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn filter_near(w: World, v: World, p: Plan, at: Scope, columns: Columns)
    requires
        p is Filter,
        ready(w, v, p, columns),
    ensures
        fates_near(table(w, p, at), table(v, p, at), columns),
{
    hide(near);
    hide(same_parts);
    hide(inputs_near);
    hide(tables_near);
    hide(own_of);
    hide(asks);
    broadcast use {same_and, heed_and};

    filter_is(w, p, at);
    filter_is(v, p, at);
    let own = own_asks(p);
    ready_heeds(w, v, p, columns);
    if let Plan::Filter { input, condition, .. } = p {
        assert(input_near(w, v, p, columns, 0, at.part(0))) by {
            reveal(inputs_near);
        }
        assert(parts(Part::Plan(p))[0].0 == Part::Plan(*input));
        same_one(w, v, one_predicate(condition), 0);
        assert(saying(w, condition) =~= saying(v, condition));
        pred_heeds(w, one_predicate(condition), own, 0, condition);
        if let (Ok(a), Ok(b)) = (table(w, *input, at.part(0)), table(v, *input, at.part(0))) {
            filter_rows(saying(w, condition), a, b, columns, own, at.part(9));
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn map_near(w: World, v: World, p: Plan, at: Scope, columns: Columns)
    requires
        p is Map,
        ready(w, v, p, columns),
    ensures
        fates_near(table(w, p, at), table(v, p, at), columns),
{
    hide(near);
    hide(same_parts);
    hide(inputs_near);
    hide(tables_near);
    hide(own_of);
    hide(asks);
    broadcast use {same_and, heed_and};

    map_is(w, p, at);
    map_is(v, p, at);
    let own = own_asks(p);
    ready_heeds(w, v, p, columns);
    if let Plan::Map { input, set, keep, drop } = p {
        assert(input_near(w, v, p, columns, 0, at.part(0))) by {
            reveal(inputs_near);
        }
        assert(parts(Part::Plan(p))[0].0 == Part::Plan(*input));
        sets_same(w, v, set);
        sets_heed(w, set, own);
        assert(set_names(sets(w, set)) =~= set_names(set)) by {
            reveal(sets);
            assert forall|c: Text| #[trigger] set_names(set).contains(c) implies set_names(
                sets(w, set),
            ).contains(c) by {
                let i = choose|i: int| 0 <= i < set.len() && (#[trigger] set[i]).0 == c;
                assert(sets(w, set)[i].0 == c);
            }
        }
        if let (Ok(a), Ok(b)) = (table(w, *input, at.part(0)), table(v, *input, at.part(0))) {
            map_rows(sets(w, set), keep, drop, a, b, columns, own, at.part(9));
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn expand_near(w: World, v: World, p: Plan, at: Scope, columns: Columns)
    requires
        p is Expand,
        ready(w, v, p, columns),
    ensures
        fates_near(table(w, p, at), table(v, p, at), columns),
{
    hide(near);
    hide(same_parts);
    hide(inputs_near);
    broadcast use same_and;

    expand_is(w, p, at);
    expand_is(v, p, at);
    if let Plan::Expand { input, .. } = p {
        whole_input(w, v, p, columns, 0, *input, at.part(0));
    }
    lemma_alike(table(w, p, at), columns);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn hop_near(w: World, v: World, p: Plan, at: Scope, columns: Columns)
    requires
        p is Hop,
        ready(w, v, p, columns),
    ensures
        fates_near(table(w, p, at), table(v, p, at), columns),
{
    hide(near);
    hide(same_parts);
    hide(inputs_near);
    hide(tables_near);
    hide(own_of);
    hide(asks);
    broadcast use {same_and, heed_and};

    assert(tables_near(Seq::empty(), Seq::empty(), columns)) by {
        reveal(tables_near);
    }
    hop_is(w, p, at);
    hop_is(v, p, at);
    let own = own_asks(p);
    ready_heeds(w, v, p, columns);
    if let Plan::Hop { input, time, size, step: every, origin, partial, start, end } = p {
        assert(input_near(w, v, p, columns, 0, at.part(0))) by {
            reveal(inputs_near);
        }
        assert(parts(Part::Plan(p))[0].0 == Part::Plan(*input));
        same_one(w, v, one_term(time), 0);
        assert(reading(w, time) =~= reading(v, time));
        term_heeds(w, one_term(time), own, 0, time);
        if origin is Some {
            same_one(w, v, maybe_term(origin), 0);
        }
        let from = match origin {
            Some(origin) => term(w, origin, at.part(9).part(0)),
            None => Ok(Value::Time(0)),
        };
        if let (Ok(a), Ok(b)) = (table(w, *input, at.part(0)), table(v, *input, at.part(0))) {
            if let Ok(from) = from {
                if let Value::Time(from) = one(from) {
                    hop_rows(
                        reading(w, time),
                        taken(w.env, size),
                        taken(w.env, every),
                        from,
                        taken(w.env, partial),
                        w.run.times(),
                        (start, end),
                        a,
                        b,
                        columns,
                        own,
                        at.part(9).part(1),
                    );
                }
            }
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn group_near(w: World, v: World, p: Plan, at: Scope, columns: Columns)
    requires
        p is Group,
        ready(w, v, p, columns),
    ensures
        fates_near(table(w, p, at), table(v, p, at), columns),
{
    hide(near);
    hide(same_parts);
    hide(inputs_near);
    hide(tables_near);
    hide(own_of);
    hide(asks);
    broadcast use {same_and, heed_and};

    group_is(w, p, at);
    group_is(v, p, at);
    let own = own_asks(p);
    ready_heeds(w, v, p, columns);
    if let Plan::Group { input, names, keys, aggs: of, max_groups, past, on_empty } = p {
        assert(input_near(w, v, p, columns, 0, at.part(0))) by {
            reveal(inputs_near);
        }
        assert(parts(Part::Plan(p))[0].0 == Part::Plan(*input));
        keyed_same(w, v, keys);
        aggs_same(w, v, of);
        keyed_heed(w, keys, own);
        aggs_all_heed(w, of, own);
        if let (Ok(a), Ok(b)) = (table(w, *input, at.part(0)), table(v, *input, at.part(0))) {
            group_rows(
                w.env,
                a,
                b,
                names,
                keyed(w, keys),
                aggs(w, of),
                taken_if(w.env, max_groups),
                taken_if(w.env, past),
                taken_if(w.env, on_empty),
                own,
                at.part(9),
            );
        }
    }
    lemma_alike(table(w, p, at), columns);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn window_near(w: World, v: World, p: Plan, at: Scope, columns: Columns)
    requires
        p is Window,
        ready(w, v, p, columns),
    ensures
        fates_near(table(w, p, at), table(v, p, at), columns),
{
    hide(near);
    hide(same_parts);
    hide(inputs_near);
    hide(tables_near);
    hide(own_of);
    hide(asks);
    broadcast use {same_and, heed_and};

    window_is(w, p, at);
    window_is(v, p, at);
    let own = own_asks(p);
    ready_heeds(w, v, p, columns);
    if let Plan::Window { input, partition, order, frame: rows, before, after, aggs: of } = p {
        assert(input_near(w, v, p, columns, 0, at.part(0))) by {
            reveal(inputs_near);
        }
        assert(parts(Part::Plan(p))[0].0 == Part::Plan(*input));
        keyed_same(w, v, partition);
        ordering_same(w, v, order);
        frame_same(w, v, rows);
        if before is Some {
            same_one(w, v, maybe_predicate(before), 0);
        }
        says_same(w, v, before);
        if after is Some {
            same_one(w, v, maybe_predicate(after), 0);
        }
        says_same(w, v, after);
        aggs_same(w, v, of);
        keyed_heed(w, partition, own);
        ordering_heed(w, order, own);
        frame_heed(w, rows, own);
        says_heed(w, before, own);
        says_heed(w, after, own);
        aggs_all_heed(w, of, own);
        names_same(w, of);
        if let (Ok(a), Ok(b)) = (table(w, *input, at.part(0)), table(v, *input, at.part(0))) {
            window_rows(
                w.env,
                a,
                b,
                keyed(w, partition),
                ordering(w, order),
                frame(w, rows),
                says(w, before),
                says(w, after),
                aggs(w, of),
                columns,
                own,
                at.part(9),
            );
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn session_near(w: World, v: World, p: Plan, at: Scope, columns: Columns)
    requires
        p is Session,
        ready(w, v, p, columns),
    ensures
        fates_near(table(w, p, at), table(v, p, at), columns),
{
    hide(near);
    hide(same_parts);
    hide(inputs_near);
    broadcast use same_and;

    session_is(w, p, at);
    session_is(v, p, at);
    if let Plan::Session { input, partition, order, time, starts, ends, .. } = p {
        whole_input(w, v, p, columns, 0, *input, at.part(0));
        keyed_same(w, v, partition);
        ordering_same(w, v, order);
        same_one(w, v, one_term(time), 0);
        assert(reading(w, time) =~= reading(v, time));
        if starts is Some {
            same_one(w, v, maybe_predicate(starts), 0);
        }
        says_same(w, v, starts);
        if ends is Some {
            same_one(w, v, maybe_predicate(ends), 0);
        }
        says_same(w, v, ends);
    }
    lemma_alike(table(w, p, at), columns);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn scan_near(w: World, v: World, p: Plan, at: Scope, columns: Columns)
    requires
        p is Scan,
        ready(w, v, p, columns),
    ensures
        fates_near(table(w, p, at), table(v, p, at), columns),
{
    hide(near);
    hide(same_parts);
    hide(inputs_near);
    broadcast use same_and;

    scan_is(w, p, at);
    scan_is(v, p, at);
    if let Plan::Scan { input, partition, order, state, steps: of, emit, .. } = p {
        whole_input(w, v, p, columns, 0, *input, at.part(0));
        keyed_same(w, v, partition);
        ordering_same(w, v, order);
        sets_same(w, v, state);
        moves_same(w, v, of);
        same_one(w, v, one_predicate(emit), 0);
        assert(saying(w, emit) =~= saying(v, emit));
    }
    lemma_alike(table(w, p, at), columns);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn fill_near(w: World, v: World, p: Plan, at: Scope, columns: Columns)
    requires
        p is Fill,
        ready(w, v, p, columns),
    ensures
        fates_near(table(w, p, at), table(v, p, at), columns),
{
    hide(near);
    hide(same_parts);
    hide(inputs_near);
    broadcast use same_and;

    fill_is(w, p, at);
    fill_is(v, p, at);
    if let Plan::Fill { input, from, to, set, .. } = p {
        whole_input(w, v, p, columns, 0, *input, at.part(0));
        same_one(w, v, one_term(from), 0);
        same_one(w, v, one_term(to), 0);
        sets_same(w, v, set);
    }
    lemma_alike(table(w, p, at), columns);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn keep_near(w: World, v: World, p: Plan, at: Scope, columns: Columns)
    requires
        p is Keep,
        ready(w, v, p, columns),
    ensures
        fates_near(table(w, p, at), table(v, p, at), columns),
{
    hide(near);
    hide(same_parts);
    hide(inputs_near);
    hide(tables_near);
    hide(own_of);
    hide(asks);
    broadcast use {same_and, heed_and};

    keep_is(w, p, at);
    keep_is(v, p, at);
    let own = own_asks(p);
    ready_heeds(w, v, p, columns);
    if let Plan::Keep { input, n, per, order, ties, past } = p {
        assert(input_near(w, v, p, columns, 0, at.part(0))) by {
            reveal(inputs_near);
        }
        assert(parts(Part::Plan(p))[0].0 == Part::Plan(*input));
        keyed_same(w, v, per);
        ordering_same(w, v, order);
        keyed_heed(w, per, own);
        ordering_heed(w, order, own);
        if let (Ok(a), Ok(b)) = (table(w, *input, at.part(0)), table(v, *input, at.part(0))) {
            keep_rows(
                w.env,
                taken(w.env, n),
                keyed(w, per),
                ordering(w, order),
                taken(w.env, ties),
                taken(w.env, past),
                a,
                b,
                columns,
                own,
                at.part(9),
            );
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn path_near(w: World, v: World, p: Plan, at: Scope, columns: Columns)
    requires
        p is Path,
        ready(w, v, p, columns),
    ensures
        fates_near(table(w, p, at), table(v, p, at), columns),
{
    hide(near);
    hide(same_parts);
    hide(inputs_near);
    broadcast use same_and;

    path_is(w, p, at);
    path_is(v, p, at);
    if let Plan::Path { link, from, to, time, start, end, .. } = p {
        whole_input(w, v, p, columns, 0, *link, at.part(0));
        same_one(w, v, one_term(from), 0);
        assert(reading(w, from) =~= reading(v, from));
        same_one(w, v, one_term(to), 0);
        assert(reading(w, to) =~= reading(v, to));
        if let Some(time) = time {
            same_one(w, v, maybe_term(Some(time)), 0);
            assert(reading(w, time) =~= reading(v, time));
        }
        if start is Some {
            same_one(w, v, maybe_predicate(start), 0);
        }
        says_same(w, v, start);
        if end is Some {
            same_one(w, v, maybe_predicate(end), 0);
        }
        says_same(w, v, end);
    }
    lemma_alike(table(w, p, at), columns);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn apply_near(w: World, v: World, p: Plan, at: Scope, columns: Columns)
    requires
        p is Apply,
        ready(w, v, p, columns),
    ensures
        fates_near(table(w, p, at), table(v, p, at), columns),
{
    hide(near);
    hide(same_parts);
    hide(inputs_near);
    hide(tables_near);
    hide(own_of);
    hide(asks);
    broadcast use {same_and, heed_and};

    apply_is(w, p, at);
    apply_is(v, p, at);
    let own = own_asks(p);
    ready_heeds(w, v, p, columns);
    if let Plan::Apply { input, params, plan: inner, left, max, past } = p {
        assert(input_near(w, v, p, columns, 0, at.part(0))) by {
            reveal(inputs_near);
        }
        assert(parts(Part::Plan(p))[0].0 == Part::Plan(*input));
        sets_same(w, v, params);
        sets_heed(w, params, own);
        assert(parts(Part::Plan(p))[1].0 == Part::Plan(*inner));
        assert(gives_near(giving(w, *inner), giving(v, *inner), columns)) by {
            reveal(inputs_near);
            assert forall|x: Scope|
                fates_near(#[trigger] giving(w, *inner)(x), giving(v, *inner)(x), columns) by {
                assert(input_near(w, v, p, columns, 1, x));
            }
        }
        if let (Ok(a), Ok(b)) = (table(w, *input, at.part(0)), table(v, *input, at.part(0))) {
            apply_rows(
                w.env,
                sets(w, params),
                giving(w, *inner),
                giving(v, *inner),
                left,
                taken_if(w.env, max),
                taken_if(w.env, past),
                a,
                b,
                columns,
                own,
                at.part(9),
            );
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn join_near(w: World, v: World, p: Plan, at: Scope, columns: Columns)
    requires
        p is Join,
        ready(w, v, p, columns),
    ensures
        fates_near(table(w, p, at), table(v, p, at), columns),
{
    hide(near);
    hide(same_parts);
    hide(inputs_near);
    hide(tables_near);
    hide(own_of);
    hide(asks);
    reveal(missing_key);
    broadcast use {same_and, heed_and};

    join_is(w, p, at);
    join_is(v, p, at);
    ready_heeds(w, v, p, columns);
    if let Plan::Join { kind, left, right, on, missing, list, condition, names, clash } = p {
        assert(parts(Part::Plan(p))[0].0 == Part::Plan(*left));
        assert(parts(Part::Plan(p))[1].0 == Part::Plan(*right));
        assert(input_near(w, v, p, columns, 0, at.part(0)) && input_near(
            w,
            v,
            p,
            columns,
            1,
            at.part(1),
        )) by {
            reveal(inputs_near);
        }
        same_flat(w, v, each_pair(on));
        assert forall|i: int| 0 <= i < on.len() implies reading(w, (#[trigger] on[i]).0) == reading(
            v,
            on[i].0,
        ) && reading(w, on[i].1) == reading(v, on[i].1) by {
            assert(each_pair(on)[i] == one_term(on[i].0) + one_term(on[i].1));
            same_one(w, v, one_term(on[i].0), 0);
            same_one(w, v, one_term(on[i].1), 0);
            assert(reading(w, on[i].0) =~= reading(v, on[i].0));
            assert(reading(w, on[i].1) =~= reading(v, on[i].1));
        }
        assert(side_of(w, on, missing, list, true).terms =~= side_of(
            v,
            on,
            missing,
            list,
            true,
        ).terms);
        assert(side_of(w, on, missing, list, false).terms =~= side_of(
            v,
            on,
            missing,
            list,
            false,
        ).terms);
        if condition is Some {
            same_one(w, v, maybe_predicate(condition), 0);
        }
        says_same(w, v, condition);
        side_heeds(w, on, condition, missing, list, own_asks(p), true);
        side_heeds(w, on, condition, missing, list, own_asks(p), false);
        if let Some(q) = condition {
            one_heeds(w, maybe_predicate(condition), own_asks(p), 0);
            joined_heeds(w, on, q);
            assert(says(w, condition)->0 =~= saying(w, q)) by {
                reveal(says);
            }
        }
        assert(says(w, condition) is Some == condition is Some) by {
            reveal(says);
        }
        if let (Ok(a), Ok(b), Ok(c), Ok(d)) = (
            table(w, *left, at.part(0)),
            table(v, *left, at.part(0)),
            table(w, *right, at.part(1)),
            table(v, *right, at.part(1)),
        ) {
            join_rows(
                kind,
                a,
                b,
                c,
                d,
                side_of(w, on, missing, list, true),
                side_of(w, on, missing, list, false),
                says(w, condition),
                names,
                taken(w.env, clash),
                columns,
                own_on_side(on, condition, true),
                own_on_side(on, condition, false),
                at.part(9),
            );
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn union_near(w: World, v: World, p: Plan, at: Scope, columns: Columns)
    requires
        p is Union,
        ready(w, v, p, columns),
    ensures
        fates_near(table(w, p, at), table(v, p, at), columns),
{
    hide(near);
    hide(same_parts);
    hide(tables_near);
    union_is(w, p, at);
    union_is(v, p, at);
    if let Plan::Union { inputs, tag } = p {
        let some = untagged(tag, columns);
        assert forall|i: int| 0 <= i < inputs.len() implies fates_near(
            table(w, #[trigger] inputs[i], at.part(i as nat)),
            table(v, inputs[i], at.part(i as nat)),
            some,
        ) by {
            assert(parts(Part::Plan(p))[i].0 == Part::Plan(inputs[i]));
            assert(input_near(w, v, p, columns, i, at.part(i as nat)));
        }
        some_tables_near(w, v, inputs, at, some);
        if let (Ok(a), Ok(b)) = (tables(w, inputs, at), tables(v, inputs, at)) {
            union_rows(a, b, tag, columns);
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn box_near(w: World, v: World, p: Plan, at: Scope, columns: Columns)
    requires
        p is Opaque,
        ready(w, v, p, columns),
    ensures
        fates_near(table(w, p, at), table(v, p, at), columns),
{
    hide(near);
    hide(same_parts);
    hide(inputs_near);
    broadcast use same_and;

    box_is(w, p, at);
    box_is(v, p, at);
    if let Plan::Opaque { call, inputs, rows, sets: names, .. } = p {
        assert forall|i: int| 0 <= i < inputs.len() implies table(
            w,
            #[trigger] inputs[i],
            at.part(i as nat),
        ) == table(v, inputs[i], at.part(i as nat)) by {
            assert(parts(Part::Plan(p))[i].0 == Part::Plan(inputs[i]));
            whole_input(w, v, p, columns, i, inputs[i], at.part(i as nat));
        }
        tables_same(w, v, inputs, at);
        if let Ok(found) = tables(w, inputs, at) {
            answered_same(w, v, call, found, rows, names, at.part(9));
        }
        arguments_same(w, v, call.args, at.part(9));
    }
    lemma_alike(table(w, p, at), columns);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn values_near(w: World, v: World, p: Plan, at: Scope, columns: Columns)
    requires
        p is Values,
        ready(w, v, p, columns),
    ensures
        fates_near(table(w, p, at), table(v, p, at), columns),
{
    hide(near);
    hide(same_parts);
    hide(inputs_near);
    broadcast use same_and;

    values_is(w, p, at);
    values_is(v, p, at);
    if let Plan::Values { columns: names, rows, .. } = p {
        written_same(w, v, names, rows, at.part(9));
    }
    lemma_alike(table(w, p, at), columns);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn reference_near(w: World, v: World, p: Plan, at: Scope, columns: Columns)
    requires
        p is Reference,
        ready(w, v, p, columns),
    ensures
        fates_near(table(w, p, at), table(v, p, at), columns),
{
    hide(near);
    hide(same_parts);
    hide(inputs_near);
    broadcast use same_and;

    reference_is(w, p, at);
    reference_is(v, p, at);
    lemma_alike(table(w, p, at), columns);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn write_near(w: World, v: World, p: Plan, at: Scope, columns: Columns)
    requires
        p is Write,
        ready(w, v, p, columns),
    ensures
        fates_near(table(w, p, at), table(v, p, at), columns),
{
    hide(near);
    hide(same_parts);
    write_is(w, p, at);
    write_is(v, p, at);
    if let Plan::Write { input, .. } = p {
        assert(parts(Part::Plan(p))[0].0 == Part::Plan(*input));
        assert(input_near(w, v, p, columns, 0, at));
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn sequence_near(w: World, v: World, p: Plan, at: Scope, columns: Columns)
    requires
        p is Sequence,
        ready(w, v, p, columns),
    ensures
        fates_near(table(w, p, at), table(v, p, at), columns),
{
    hide(near);
    hide(same_parts);
    hide(inputs_near);
    reveal(missing_key);
    broadcast use same_and;

    sequence_is(w, p, at);
    sequence_is(v, p, at);
    if let Plan::Sequence { steps: of, order, until, .. } = p {
        assert forall|i: int| 0 <= i < of.len() implies step(
            w,
            #[trigger] of[i],
            at.part(0).part(i as nat),
        ) == step(v, of[i], at.part(0).part(i as nat)) by {
            assert(parts(Part::Plan(p))[i].0 == Part::Step(of[i]));
            let here = at.part(0).part(i as nat);
            assert(input_near(w, v, p, columns, i, here)) by {
                reveal(inputs_near);
            }
        }
        steps_same(w, v, of, at.part(0));
        ordering_same(w, v, order);
        if let Some(u) = until {
            let i = (some_steps(of) + order_terms(order)).len() as int;
            assert(until_parts(until)[0].0 == Part::Plan(*u.input));
            assert(parts(Part::Plan(p))[i].0 == Part::Plan(*u.input));
            whole_input(w, v, p, columns, i, *u.input, at.part(1));
            reads_same(w, v, u.by);
        }
    }
    lemma_alike(table(w, p, at), columns);
}

/// A source, read by any window.
#[verifier::spinoff_prover]
proof fn reached_near(
    w: World,
    v: World,
    names: Seq<Text>,
    clock: Choice<Clock>,
    reach: Reach,
    at: Scope,
    columns: Columns,
)
    requires
        differ_in_events(w, v),
        same_parts(w, v, reach_terms(reach)),
        sources_near(w, v, names, columns),
    ensures
        fates_near(
            reached(w, names, clock, reach, at),
            reached(v, names, clock, reach, at),
            columns,
        ),
{
    hide(near);
    hide(tables_near);
    hide(nodes::source);
    hide(same_parts);
    reveal(reached);
    reveal(term);
    broadcast use same_and;

    if let Reach::Between(from, to) = reach {
        same_one(w, v, one_term(from), 0);
        same_one(w, v, one_term(to), 0);
        assert(term(w, from, at.part(0)) == term(v, from, at.part(0)));
        assert(term(w, to, at.part(1)) == term(v, to, at.part(1)));
    }
}

/// The terms of a plan, by the induction.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_own(w: World, v: World, p: Plan, columns: Columns)
    requires
        differ_in_events(w, v),
        agree(w, v, Part::Plan(p), columns),
    ensures
        same_parts(w, v, parts(Part::Plan(p))),
        every_heeds(w, parts(Part::Plan(p))),
    decreases w.left, p, 0nat,
{
    hide(agree);
    hide(near);
    hide(parts);
    hide(part_heeds);
    let of = Part::Plan(p);
    assert forall|i: int| 0 <= i < parts(of).len() implies same_part(
        w,
        v,
        (#[trigger] parts(of)[i]).0,
    ) && part_heeds(w, parts(of)[i].0) by {
        let part = parts(of)[i].0;
        lemma_smaller(p, i);
        lemma_agree(w, v, of, columns, i);
        if part is Term || part is Predicate {
            lemma_agree_term(w, v, part, need(of, i, columns), Columns::all());
            lemma_same_part(w, v, part, p);
        } else {
            assert(part_heeds(w, part)) by {
                reveal(part_heeds);
            }
        }
    }
}

/// A term or a predicate that agrees is the same everywhere.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_same_part(w: World, v: World, part: Part, p: Plan)
    requires
        differ_in_events(w, v),
        agree(w, v, part, Columns::all()),
        part is Term || part is Predicate,
        smaller(part, p),
    ensures
        same_part(w, v, part),
        part_heeds(w, part),
    decreases w.left, p, 0nat, 0nat,
{
    hide(agree);
    hide(asks);
    let sides = |side: Text| Columns::all();
    assert(good(w, v, part, Columns::all(), sides));
    lemma_agree_self(w, part, Columns::all());
    let (columns, own) = (asks(part, None), own_sides(part));
    assert(good(w, w, part, columns, own));
    match part {
        Part::Term(x) => {
            assert forall|at: Scope| #[trigger] term(w, x, at) == term(v, x, at) by {
                lemma_term(w, v, x, at, at, Columns::all(), sides);
            }
            assert forall|a: Scope, b: Scope| #[trigger]
                scopes_near(a, b, asks(part, None), own_sides(part)) implies term(w, x, a) == term(
                w,
                x,
                b,
            ) by {
                lemma_term(w, w, x, a, b, columns, own);
            }
        },
        Part::Predicate(q) => {
            assert forall|at: Scope| #[trigger] pred(w, q, at) == pred(v, q, at) by {
                lemma_pred(w, v, q, at, at, Columns::all(), sides);
            }
            assert forall|a: Scope, b: Scope| #[trigger]
                scopes_near(a, b, asks(part, None), own_sides(part)) implies pred(w, q, a) == pred(
                w,
                q,
                b,
            ) by {
                lemma_pred(w, w, q, a, b, columns, own);
            }
        },
        _ => {},
    }
}

/// A step, by the induction.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_step(w: World, v: World, s: Step, at: Scope, p: Plan)
    requires
        differ_in_events(w, v),
        agree(w, v, Part::Step(s), Columns::all()),
        is_smaller_than(s, p),
    ensures
        step(w, s, at) == step(v, s, at),
    decreases w.left, p, 0nat, 1nat,
{
    hide(agree);
    hide(near);
    hide(same_parts);
    let of = Part::Step(s);
    let all = parts(of);
    assert(all[0].0 == Part::Plan(*s.input));
    assert(is_smaller_than(*s.input, s));
    lemma_agree(w, v, of, Columns::all(), 0);
    lemma_table(w, v, *s.input, at, Columns::all());
    lemma_full(table(w, *s.input, at), table(v, *s.input, at));
    assert(same_parts(w, v, some_terms(s.by))) by {
        reveal(same_parts);
        assert forall|i: int| 0 <= i < s.by.len() implies same_part(
            w,
            v,
            (#[trigger] some_terms(s.by)[i]).0,
        ) by {
            assert(all[i + 1] == some_terms(s.by)[i]);
            assert(is_smaller_than(s.by, s));
            assert(is_smaller_than(s.by[i], s.by));
            lemma_agree(w, v, of, Columns::all(), i + 1);
            lemma_same_part(w, v, all[i + 1].0, p);
        }
    }
    if let Some(q) = s.condition {
        let i = 1 + s.by.len() as int;
        assert(all[i].0 == Part::Predicate(q));
        assert(is_smaller_than(s.condition, s));
        assert(is_smaller_than(q, s.condition));
        lemma_agree(w, v, of, Columns::all(), i);
        lemma_same_part(w, v, all[i].0, p);
    }
    step_same(w, v, s, at);
}

/// A step is asked for whole rows.
proof fn steps_whole(p: Plan, i: int, columns: Columns)
    requires
        0 <= i < parts(Part::Plan(p)).len(),
        parts(Part::Plan(p))[i].0 is Step,
    ensures
        need(Part::Plan(p), i, columns) == Columns::all(),
{
    hide(own_of);
    hide(asks);
}

/// The inputs of a plan, by the induction.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_inputs(w: World, v: World, p: Plan, columns: Columns)
    requires
        differ_in_events(w, v),
        agree(w, v, Part::Plan(p), columns),
    ensures
        inputs_near(w, v, p, columns),
    decreases w.left, p, 0nat, 2nat,
{
    hide(agree);
    hide(near);
    hide(parts);
    hide(fates_near);
    let of = Part::Plan(p);
    assert forall|i: int, at: Scope| #[trigger] input_near(w, v, p, columns, i, at) by {
        if 0 <= i < parts(of).len() {
            lemma_smaller(p, i);
            lemma_agree(w, v, of, columns, i);
            match parts(of)[i].0 {
                Part::Plan(q) => lemma_table(w, v, q, at, need(of, i, columns)),
                Part::Step(s) => {
                    steps_whole(p, i, columns);
                    lemma_step(w, v, s, at, p);
                },
                _ => {},
            }
        }
    }
}

/// A named plan, by the induction.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_ref(w: World, v: World, p: Plan, at: Scope, columns: Columns)
    requires
        p is Ref,
        differ_in_events(w, v),
        agree(w, v, Part::Plan(p), columns),
    ensures
        fates_near(table(w, p, at), table(v, p, at), columns),
    decreases w.left, p, 0nat, 0nat,
{
    hide(near);
    hide(sources_near);
    ref_is(w, p, at);
    ref_is(v, p, at);
    if let Plan::Ref { plan } = p {
        if w.left > 0 && w.module.plans.contains_key(plan) {
            let way: Way = Seq::empty();
            assert(part_at(Part::Plan(p), way) == Some(Part::Plan(p)));
            assert(asked(Part::Plan(p), columns, way) == columns);
            assert(agree(w.deeper(), v.deeper(), Part::Plan(w.module.plans[plan]), columns));
            let here = if w.module.once.contains(plan) {
                Scope::empty(Site { run: at.site.run, way: seq![Crumb::Plan(plan)] })
            } else {
                Scope { site: at.site.at(Crumb::Plan(plan)), ..at }
            };
            lemma_table(w.deeper(), v.deeper(), w.module.plans[plan], here, columns);
        } else {
            lemma_alike(table(w, p, at), columns);
        }
    }
}

/// A plan gives the same, in the columns it is asked for.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub proof fn lemma_table(w: World, v: World, p: Plan, at: Scope, columns: Columns)
    requires
        differ_in_events(w, v),
        agree(w, v, Part::Plan(p), columns),
    ensures
        fates_near(table(w, p, at), table(v, p, at), columns),
    decreases w.left, p, 1nat,
{
    hide(agree);
    hide(near);
    hide(sources_near);
    hide(inputs_near);
    hide(same_parts);
    hide(fates_near);
    lemma_own(w, v, p, columns);
    lemma_inputs(w, v, p, columns);
    match p {
        Plan::Source { names, clock, window } => {
            lemma_itself(w, v, p, columns);
            source_is(w, p, at);
            source_is(v, p, at);
            reached_near(w, v, names, clock, window, at.part(9), columns);
        },
        Plan::Alerts { rule, clock, window } => {
            lemma_itself(w, v, p, columns);
            alerts_is(w, p, at);
            alerts_is(v, p, at);
            reached_near(w, v, seq!["alerts:"@ + rule], clock, window, at.part(9), columns);
        },
        Plan::Reference { .. } => reference_near(w, v, p, at, columns),
        Plan::Values { .. } => values_near(w, v, p, at, columns),
        Plan::Ref { .. } => lemma_ref(w, v, p, at, columns),
        Plan::Filter { .. } => filter_near(w, v, p, at, columns),
        Plan::Map { .. } => map_near(w, v, p, at, columns),
        Plan::Expand { .. } => expand_near(w, v, p, at, columns),
        Plan::Hop { .. } => hop_near(w, v, p, at, columns),
        Plan::Union { .. } => union_near(w, v, p, at, columns),
        Plan::Group { .. } => group_near(w, v, p, at, columns),
        Plan::Window { .. } => window_near(w, v, p, at, columns),
        Plan::Session { .. } => session_near(w, v, p, at, columns),
        Plan::Scan { .. } => scan_near(w, v, p, at, columns),
        Plan::Fill { .. } => fill_near(w, v, p, at, columns),
        Plan::Keep { .. } => keep_near(w, v, p, at, columns),
        Plan::Join { .. } => join_near(w, v, p, at, columns),
        Plan::Sequence { .. } => sequence_near(w, v, p, at, columns),
        Plan::Path { .. } => path_near(w, v, p, at, columns),
        Plan::Apply { .. } => apply_near(w, v, p, at, columns),
        Plan::Opaque { .. } => box_near(w, v, p, at, columns),
        Plan::Write { .. } => write_near(w, v, p, at, columns),
    }
}

/// What agrees does itself.
proof fn lemma_itself(w: World, v: World, p: Plan, columns: Columns)
    requires
        agree(w, v, Part::Plan(p), columns),
    ensures
        p matches Plan::Source { names, .. } ==> sources_near(w, v, names, columns),
        p matches Plan::Alerts { rule, .. } ==> sources_near(
            w,
            v,
            seq!["alerts:"@ + rule],
            columns,
        ),
{
    hide(sources_near);
    let way: Way = Seq::empty();
    assert(part_at(Part::Plan(p), way) == Some(Part::Plan(p)));
    assert(asked(Part::Plan(p), columns, way) == columns);
}

} // verus!
