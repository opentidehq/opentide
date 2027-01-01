//! The meaning's half of `split()`: runs that are the pieces of their events, one run
//! after another, are what `rows::split` states.
//!
//! [`lemma_expand_behind`] asks of an `expand` node what each event gives (`does`), and
//! that the meaning says it of the runs (`said_of`). Here `does` is [`split_run`], which
//! speaks of one event and the fields that are named, and `said_of` is proved of it
//! ([`lemma_split_said`]). So [`lemma_split_behind`] gives the stage of `split()`'s
//! meaning for a node whose runs are these. No node of the lowering is shown to be one
//! yet.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Layout, list_column};
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, has_plans};
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Call;

#[cfg(verus_keep_ghost)]
use super::super::super::stages::arrays::{in_any_order, split_args, split_means};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::named::{agree_on, on_named, query_name};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::rows::{each_or_none, ends_at, piece, pieces_of, split};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Event, Events};
#[cfg(verus_keep_ghost)]
use super::super::sort_nodes::any_order;
#[cfg(verus_keep_ghost)]
use super::super::{Shape, behind, flows};
#[cfg(verus_keep_ghost)]
use super::expands::{expands_by, lemma_expand_behind, runs_of, said_of};

verus! {

/// Whether two events have the same in each field that `named` holds of.
pub open spec fn same_named(a: Event, b: Event, named: spec_fn(Text) -> bool) -> bool {
    forall|name: Text| name.len() > 0 && #[trigger] named(name) ==> a(name) == b(name)
}

/// What `split()` of `array` may make of one event, as far as the named fields go: a
/// piece for each element up to the first gap, and for an event without one, nothing or
/// the event.
pub open spec fn split_run(array: Text, named: spec_fn(Text) -> bool) -> spec_fn(
    Ground,
    Event,
    Events,
) -> bool {
    |g: Ground, x: Event, run: Events|
        exists|n: nat|
            {
                &&& #[trigger] ends_at(x, array, n)
                &&& n > 0 ==> run.len() == n && forall|k: int|
                    0 <= k < n ==> same_named(#[trigger] run[k], piece(x, array, k as nat), named)
                &&& n == 0 ==> run.len() == 0 || (run.len() == 1 && same_named(run[0], x, named))
            }
}

/// `rows::split` of the events of a run of the query.
pub open spec fn split_base(array: Text) -> spec_fn(Ground, Events, Events) -> bool {
    |g: Ground, before: Events, after: Events| split(rows_asked(g), before, array, after)
}

/// An array ends at one place.
proof fn lemma_one_end(e: Event, array: Text, n: nat, m: nat)
    requires
        ends_at(e, array, n),
        ends_at(e, array, m),
    ensures
        n == m,
{
}

/// Runs that agree one by one agree as one run.
pub(in crate::cql) proof fn lemma_runs_agree(
    a: Seq<Events>,
    b: Seq<Events>,
    named: spec_fn(Text) -> bool,
)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> agree_on(#[trigger] a[i], b[i], named),
    ensures
        agree_on(a.flatten(), b.flatten(), named),
    decreases a.len(),
{
    if a.len() > 0 {
        let (x, y) = (a.drop_first(), b.drop_first());
        assert forall|i: int| 0 <= i < x.len() implies agree_on(#[trigger] x[i], y[i], named) by {
            assert(x[i] == a[i + 1] && y[i] == b[i + 1]);
        }
        lemma_runs_agree(x, y, named);
        assert(agree_on(a[0], b[0], named));
        let (p, r) = (a.flatten(), b.flatten());
        assert(p == a.first() + x.flatten());
        assert(r == b.first() + y.flatten());
        assert forall|k: int, name: Text|
            0 <= k < p.len() && name.len() > 0 && #[trigger] named(name) implies (#[trigger] p[k])(
            name,
        ) == r[k](name) by {
            let n = a[0].len();
            if k < n {
                assert(p[k] == a[0][k] && r[k] == b[0][k]);
            } else {
                assert(p[k] == x.flatten()[k - n] && r[k] == y.flatten()[k - n]);
            }
        }
    }
}

/// What `rows::split` states of some events has, in the named fields, what their runs
/// have.
pub(in crate::cql) proof fn lemma_split_said(array: Text, named: spec_fn(Text) -> bool)
    ensures
        said_of(split_run(array, named), split_base(array), named),
{
    let does = split_run(array, named);
    let base = split_base(array);
    assert forall|g: Ground, before: Events, runs: Seq<Events>| #[trigger]
        runs_of(does, g, before, runs) implies exists|made: Events| #[trigger]
        base(g, before, made) && agree_on(made, runs.flatten(), named) by {
        let count = |e: Event| choose|n: nat| ends_at(e, array, n);
        let of = pieces_of(array, count);
        let kept = Seq::new(before.len(), |i: int| runs[i].len() > 0);
        let parts = Seq::new(
            before.len(),
            |i: int|
                match of(before[i]) {
                    Some(made) => made,
                    None => if kept[i] {
                        seq![before[i]]
                    } else {
                        Seq::empty()
                    },
                },
        );
        let made = parts.flatten();
        assert forall|i: int| 0 <= i < before.len() implies ends_at(
            before[i],
            array,
            #[trigger] count(before[i]),
        ) && agree_on(parts[i], runs[i], named) by {
            let x = before[i];
            assert(does(g, x, runs[i]));
            let n = choose|n: nat|
                {
                    &&& #[trigger] ends_at(x, array, n)
                    &&& n > 0 ==> runs[i].len() == n && forall|k: int|
                        0 <= k < n ==> same_named(
                            #[trigger] runs[i][k],
                            piece(x, array, k as nat),
                            named,
                        )
                    &&& n == 0 ==> runs[i].len() == 0 || (runs[i].len() == 1 && same_named(
                        runs[i][0],
                        x,
                        named,
                    ))
                };
            assert(ends_at(x, array, count(x)));
            lemma_one_end(x, array, n, count(x));
            assert forall|k: int, name: Text|
                0 <= k < parts[i].len() && name.len() > 0 && #[trigger] named(name) implies (
            #[trigger] parts[i][k])(name) == runs[i][k](name) by {
                if n > 0 {
                    assert(parts[i][k] == piece(x, array, k as nat));
                    assert(same_named(runs[i][k], piece(x, array, k as nat), named));
                } else {
                    assert(parts[i][k] == x);
                    assert(same_named(runs[i][0], x, named));
                }
            }
        }
        lemma_runs_agree(parts, runs, named);
        assert(each_or_none(before, of, made)) by {
            assert(kept.len() == before.len());
        }
        assert(split(rows_asked(g), before, array, made));
        assert(base(g, before, made));
    }
}

/// The stage of [`lemma_split_behind`] is one that `split()` means.
pub(in crate::cql) proof fn lemma_split_meant(query: Text, cols: Layout, call: Call, array: Text)
    requires
        split_args(call) == Some(array),
        !cols.lists.contains(list_column(array)),
    ensures
        split_means(
            query,
            cols,
            call,
            on_named(in_any_order(split_base(array)), |name: Text| query_name(query, name)),
        ),
{
    let stated = |g: Ground, before: Events, after: Events|
        split(rows_asked(g), before, array, after);
    assert(split_base(array) =~= stated);
}

/// A node whose runs are the pieces of its events is a flow behind `split()`'s meaning.
pub(in crate::cql) proof fn lemma_split_behind(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    t: Shape,
    may: spec_fn(Ground, Events) -> bool,
    array: Text,
    named: spec_fn(Text) -> bool,
)
    requires
        flows(input, names, s, may),
        t.by == any_order(),
        forall|w: World, p: means::Plan| #[trigger]
            says_plan(j, p) && #[trigger] has_plans(w, names) ==> expands_by(
                w,
                p,
                input,
                Shape { by: any_order(), ..s },
                t,
                split_run(array, named),
            ),
    ensures
        flows(j, names, t, behind(may, on_named(in_any_order(split_base(array)), named))),
{
    lemma_split_said(array, named);
    lemma_expand_behind(
        j,
        input,
        names,
        s,
        t,
        may,
        split_run(array, named),
        split_base(array),
        named,
    );
}

} // verus!
