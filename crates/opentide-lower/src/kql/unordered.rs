//! Which rows may come in any order (#5243): those of a table, and what the stages that go row
//! by row make of them. A `take` of such rows is covered ([`super::cut::covers_take`]).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop, is_order};
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

use super::cut::{any_order, covers_take, keeps_so_many};
use super::meaning::tables::rows::{
    Rows, events_of, exactly, in_any_order, in_order_of, picks, then,
};
use super::meaning::tables::{all_kept, as_kql_has, where_rows, workspace, workspace_columns};
use super::meaning::{Asked, Tabled};
use super::sorted::{
    Each, all_given, alone, by_each, commutes, lemma_in_order, lemma_of_some_order,
    lemma_some_order, where_each,
};
use super::staged::after_stage;
use super::tree::{Does, Expr, Stage};
use crate::told::orders::{
    as_often, lemma_each_run, lemma_run_back, lemma_same_turned, lemma_turned_same, turned,
};

verus! {

/// Whether rows may come in any order, by which rows there are.
pub(in crate::kql) open spec fn mixes(may: Rows) -> bool {
    forall|a: Seq<Record>, b: Seq<Record>|
        #![trigger as_often(a, b), may(Ok(b))]
        may(Ok(a)) && as_often(a, b) ==> may(Ok(b))
}

/// The two ways to say so.
proof fn lemma_mixes(t: Tabled)
    ensures
        any_order(t) <==> mixes(t.may),
{
    if any_order(t) {
        assert forall|a: Seq<Record>, b: Seq<Record>|
            #![trigger as_often(a, b), (t.may)(Ok(b))]
            (t.may)(Ok(a)) && as_often(a, b) implies (t.may)(Ok(b)) by {
            let order = lemma_same_turned(a, b);
            lemma_in_order(a, order);
        }
    }
    if mixes(t.may) {
        assert forall|rows: Seq<Record>, order: Seq<int>|
            #![trigger in_order_of(rows, order)]
            (t.may)(Ok(rows)) && is_order(order, rows.len()) implies (t.may)(
            Ok(in_order_of(rows, order)),
        ) by {
            lemma_in_order(rows, order);
            lemma_turned_same(rows, order);
        }
    }
}

/// Rows in every order may come in any.
proof fn lemma_any_mixes(may: Rows)
    ensures
        mixes(in_any_order(may)),
{
    let all = in_any_order(may);
    assert forall|a: Seq<Record>, b: Seq<Record>|
        #![trigger as_often(a, b), all(Ok(b))]
        all(Ok(a)) && as_often(a, b) implies all(Ok(b)) by {
        let first = lemma_of_some_order(may, a);
        lemma_some_order(may, first, b);
    }
}

/// The rows of a table of the workspace may come in any order.
pub(in crate::kql) proof fn lemma_table_mixes(q: Asked, name: Text)
    ensures
        any_order(workspace(q, name)),
{
    match workspace_columns(q, name) {
        Some(columns) => {
            let rows = events_of(q.events, name).map_values(
                |row: Record| as_kql_has(all_kept(q, columns), row),
            );
            lemma_any_mixes(exactly(Ok(rows)));
        },
        None => lemma_any_mixes(exactly(Ok(events_of(q.events, name)))),
    }
    lemma_mixes(workspace(q, name));
}

/// What a stage that goes row by row makes of such rows, one of each at most, may come in any
/// order.
proof fn lemma_each_mixes(may: Rows, one: Each)
    requires
        mixes(may),
        alone(one),
        forall|a: Seq<Record>, i: int, g: Fate<Seq<Record>>| #[trigger]
            one(a)(i, g) && 0 <= i < a.len() ==> (g matches Ok(of) ==> of.len() <= 1),
    ensures
        mixes(then(may, by_each(one))),
{
    let make = by_each(one);
    let made = then(may, make);
    assert forall|out: Seq<Record>, want: Seq<Record>|
        #![trigger as_often(out, want), made(Ok(want))]
        made(Ok(out)) && as_often(out, want) implies made(Ok(want)) by {
        let f = Ok::<Seq<Record>, Stop>(out);
        let g = choose|g: Fate<Seq<Record>>| #[trigger]
            may(g) && match g {
                Err(stop) => f == Err::<Seq<Record>, Stop>(stop),
                Ok(rows) => make(rows)(f),
            };
        let rows = g->Ok_0;
        let n = rows.len();
        let pick = choose|pick: spec_fn(int) -> Fate<Seq<Record>>| #[trigger]
            picks(n, one(rows), pick, f);
        assert forall|i: int| 0 <= i < n implies ((#[trigger] pick(i)) matches Err(stop)
            ==> stop is Row) by {
            assert(one(rows)(i, pick(i)));
        }
        lemma_each_run(n, pick);
        let was = all_given(n, pick);
        assert forall|i: int| 0 <= i < was.len() implies (#[trigger] was[i]).len() <= 1 by {
            assert(one(rows)(i, pick(i)));
        }
        let order = lemma_run_back(was, want);
        let to = turned(rows, order);
        let other = |i: int| pick(order[i]);
        assert forall|i: int| 0 <= i < n implies one(to)(i, #[trigger] other(i)) by {
            assert(0 <= order[i] < n);
            assert(one(rows)(order[i], pick(order[i])));
            assert(to[i] == rows[order[i]]);
        }
        assert forall|i: int| 0 <= i < n implies ((#[trigger] other(i)) matches Err(stop)
            ==> stop is Row) by {
            assert(one(to)(i, other(i)));
        }
        lemma_each_run(n, other);
        assert(all_given(n, other) =~= turned(was, order)) by {
            assert forall|i: int| 0 <= i < n implies all_given(n, other)[i] == turned(
                was,
                order,
            )[i] by {
                assert(0 <= order[i] < n);
            }
        }
        let h = Ok::<Seq<Record>, Stop>(want);
        assert(picks(n, one(to), other, h));
        lemma_turned_same(rows, order);
        let next = Ok::<Seq<Record>, Stop>(to);
        assert(may(next) && make(to)(h));
    }
}

/// `where` of rows in any order gives them in any order, where it asks each row alone.
pub(in crate::kql) proof fn lemma_where_mixes(q: Asked, t: Tabled, s: Stage)
    requires
        s.is matches Does::Where(e) && e is Some,
        any_order(t),
        commutes(q, t, s),
    ensures
        any_order(after_stage(q, t, s)),
{
    if let Does::Where(Some(e)) = s.is {
        let one = where_each(q, t, e);
        lemma_mixes(t);
        lemma_each_mixes(t.may, one);
        assert(where_rows(q, t, e) =~= by_each(one));
        let u = after_stage(q, t, s);
        assert(u.may == then(t.may, by_each(one)));
        lemma_mixes(u);
    }
}

/// `T | take n` is covered, and `T | where … | take n`.
proof fn check_a_take_is_covered(q: Asked, name: Text, s: Stage, word: Text, n: Option<Expr>)
    requires
        keeps_so_many(n),
        s.is matches Does::Where(e) && e is Some,
        commutes(q, workspace(q, name), s),
    ensures
        covers_take(workspace(q, name), word, n),
        covers_take(after_stage(q, workspace(q, name), s), word, n),
{
    lemma_table_mixes(q, name);
    lemma_where_mixes(q, workspace(q, name), s);
}

} // verus!
