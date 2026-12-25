//! What each node makes of a table without rows: none, wherever its rows come
//! from that table.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::aggregate::*;
use crate::env::*;
use crate::keys::*;
use crate::module::*;
#[cfg(verus_keep_ghost)]
use crate::nodes::{self, *};
#[cfg(verus_keep_ghost)]
use crate::sequence::{self, *};
use crate::truth::Truth;
use crate::value::*;
use crate::words::*;

verus! {

/// Whether there is no row, or no table at all.
pub open spec fn none<T>(of: Fate<Seq<T>>) -> bool {
    of matches Ok(rows) ==> rows.len() == 0
}

/// What gives nothing for each number gives nothing.
pub broadcast proof fn nothing_for_each<T>(n: nat, f: spec_fn(int) -> Fate<Seq<T>>)
    requires
        forall|i: int| 0 <= i < n ==> none(#[trigger] f(i)),
    ensures
        none(#[trigger] each_row(n, f)),
    decreases n,
{
    if n > 0 {
        nothing_for_each((n - 1) as nat, f);
        assert(none(f(n - 1)));
    }
}

/// Each value is what the function gives.
pub broadcast proof fn each_is_there<T>(n: nat, f: spec_fn(int) -> Fate<T>)
    ensures
        #[trigger] each(n, f) matches Ok(all) ==> all.len() == n && forall|i: int|
            0 <= i < n ==> f(i) == Ok::<T, Stop>(#[trigger] all[i]),
    decreases n,
{
    if n > 0 {
        each_is_there((n - 1) as nat, f);
    }
}

/// Nothing is left of what no element passes.
pub broadcast proof fn nothing_left<T>(of: Seq<T>, p: spec_fn(T) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> !p(#[trigger] of[i]),
    ensures
        (#[trigger] of.filter(p)).len() == 0,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies !p(#[trigger] rest[i]) by {
            assert(rest[i] == of[i]);
        }
        nothing_left(rest, p);
        assert(!p(of[of.len() - 1]));
    }
}

/// Empty lists make an empty one.
pub broadcast proof fn nothing_flat<T>(of: Seq<Seq<T>>)
    requires
        forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).len() == 0,
    ensures
        (#[trigger] of.flatten()).len() == 0,
    decreases of.len(),
{
    if of.len() > 0 {
        let rest = of.drop_first();
        assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]).len() == 0 by {
            assert(rest[i] == of[i + 1]);
        }
        nothing_flat(rest);
        assert(of.first() == of[0]);
    }
}

/// No row passes a predicate that is true of none.
pub broadcast proof fn nothing_passed(table: Table, says: Says, at: Scope)
    requires
        forall|at: Scope| #[trigger] there(at) ==> says(at) != Ok::<_, Stop>(Truth::True),
    ensures
        none(#[trigger] filter(table, says, at)),
{
    reveal(filter);
    broadcast use nothing_for_each;

    assert forall|at: Scope| #[trigger] says(at) != Ok::<_, Stop>(Truth::True) by {
        assert(there(at));
    }
}

/// Without rows, none.
pub broadcast proof fn nothing_filtered(table: Table, says: Says, at: Scope)
    requires
        table.len() == 0,
    ensures
        none(#[trigger] filter(table, says, at)),
{
    reveal(filter);
}

/// Without rows, none.
pub broadcast proof fn nothing_mapped(
    table: Table,
    sets: Sets,
    keep: Option<crate::module::Naming>,
    drop: crate::module::Naming,
    at: Scope,
)
    requires
        table.len() == 0,
    ensures
        none(#[trigger] nodes::map(table, sets, keep, drop, at)),
{
    reveal(nodes::map);
}

/// Without rows, none.
pub broadcast proof fn nothing_hops(
    table: Table,
    time: Reads,
    size: int,
    step: int,
    origin: int,
    partial: DropKeep,
    run: Run,
    names: (Text, Text),
    at: Scope,
)
    requires
        table.len() == 0,
    ensures
        none(#[trigger] hop(table, time, size, step, origin, partial, run, names, at)),
{
    reveal(hop);
}

/// The union of one table without rows.
pub broadcast proof fn nothing_in_union(tables: Seq<Table>, tag: Option<Text>)
    requires
        forall|i: int| 0 <= i < tables.len() ==> (#[trigger] tables[i]).len() == 0,
    ensures
        (#[trigger] union(tables, tag)).len() == 0,
{
    reveal(union);
    broadcast use nothing_flat;

}

/// Without rows, none.
pub broadcast proof fn nothing_grouped(
    e: Env,
    table: Table,
    names: Seq<Text>,
    by: KeyedBy,
    aggs: Seq<AggregateOf>,
    max_groups: Option<nat>,
    past: Option<PastGroups>,
    on_empty: Option<OnEmpty>,
    at: Scope,
)
    requires
        table.len() == 0,
        names.len() > 0 || on_empty != Some(OnEmpty::Row),
    ensures
        none(#[trigger] group(e, table, names, by, aggs, max_groups, past, on_empty, at)),
{
    reveal(group);
}

/// Without rows, none.
pub broadcast proof fn nothing_windowed(
    e: Env,
    table: Table,
    by: KeyedBy,
    order: Seq<By>,
    frame: FrameOf,
    before: Option<Says>,
    after: Option<Says>,
    aggs: Seq<AggregateOf>,
    at: Scope,
)
    requires
        table.len() == 0,
    ensures
        none(#[trigger] window(e, table, by, order, frame, before, after, aggs, at)),
{
    reveal(window);
}

/// Without rows, none.
pub broadcast proof fn nothing_in_sessions(
    e: Env,
    table: Table,
    by: KeyedBy,
    order: Seq<By>,
    s: Sessions,
    name: Text,
    first: Option<Text>,
    at: Scope,
)
    requires
        table.len() == 0,
    ensures
        none(#[trigger] session(e, table, by, order, s, name, first, at)),
{
    reveal(session);
}

/// Without rows, none.
pub broadcast proof fn nothing_scanned(
    e: Env,
    table: Table,
    by: KeyedBy,
    order: Seq<By>,
    state: Sets,
    steps: Seq<(Says, Sets)>,
    emit: Says,
    at: Scope,
)
    requires
        table.len() == 0,
    ensures
        none(#[trigger] scan(e, table, by, order, state, steps, emit, at)),
{
    reveal(scan);
}

/// Without rows, none.
pub broadcast proof fn nothing_kept(
    e: Env,
    table: Table,
    n: nat,
    per: KeyedBy,
    order: Seq<By>,
    ties: KeepTies,
    past: PastKeep,
    at: Scope,
)
    requires
        table.len() == 0,
    ensures
        none(#[trigger] keep(e, table, n, per, order, ties, past, at)),
{
    reveal(keep);
}

/// Without rows, none.
pub broadcast proof fn nothing_linked(
    table: Table,
    from: Reads,
    to: Reads,
    min: nat,
    max: Option<nat>,
    time: Option<Reads>,
    start: Option<Says>,
    end: Option<Says>,
    names: (Text, Text, Text),
    at: Scope,
)
    requires
        table.len() == 0,
    ensures
        none(#[trigger] path(table, from, to, min, max, time, start, end, names, at)),
{
    reveal(path);
    broadcast use {nothing_left, nothing_flat};

}

/// A join without the rows of a side it needs.
#[verifier::spinoff_prover]
pub broadcast proof fn nothing_joined(
    kind: JoinKind,
    left: Table,
    right: Table,
    left_by: KeyedBy,
    right_by: KeyedBy,
    condition: Option<Says>,
    names: Map<Text, Text>,
    clash: Clash,
    at: Scope,
)
    requires
        (left.len() == 0 && !(kind is Right) && !(kind is Full)) || (right.len() == 0 && (
        kind is Inner || kind is Right || kind is Semi)),
    ensures
        none(#[trigger] join(kind, left, right, left_by, right_by, condition, names, clash, at)),
{
    reveal(join);
    broadcast use {each_is_there, nothing_flat, nothing_left};

}

/// An `apply` without rows.
pub broadcast proof fn nothing_to_apply(
    e: Env,
    table: Table,
    params: Sets,
    inner: spec_fn(Scope) -> Fate<Table>,
    left: bool,
    max: Option<nat>,
    past: Option<PastApply>,
    at: Scope,
)
    requires
        table.len() == 0,
    ensures
        none(#[trigger] apply(e, table, params, inner, left, max, past, at)),
{
    reveal(apply);
}

/// True: a name for a scope that a plan is evaluated in.
pub closed spec fn there(at: Scope) -> bool {
    true
}

/// So it is.
pub proof fn is_there(at: Scope)
    ensures
        there(at),
{
}

/// An `apply` whose plan gives none.
#[verifier::spinoff_prover]
pub broadcast proof fn nothing_applied(
    e: Env,
    table: Table,
    params: Sets,
    inner: spec_fn(Scope) -> Fate<Table>,
    max: Option<nat>,
    past: Option<PastApply>,
    at: Scope,
)
    requires
        forall|at: Scope| #[trigger] there(at) ==> none(inner(at)),
    ensures
        none(#[trigger] apply(e, table, params, inner, false, max, past, at)),
{
    reveal(apply);
    broadcast use nothing_for_each;

    assert forall|at: Scope| none(#[trigger] inner(at)) by {
        assert(there(at));
    }
}

} // verus!
