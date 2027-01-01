//! What the stages of one family do to a flow (S-B: branches, saved searches and orders): a
//! flow does not depend on the text of the query, so a saved search, which has a text of its own,
//! is lowered over the flow of the statement around it; and what is behind some stages is what is
//! behind the one stage that runs them one after another.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Table;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, table_of};

#[cfg(verus_keep_ghost)]
use super::super::meaning::{Layout, field};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::branches::{piped, starts};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::chain::{one_after_another, reads_chain};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, Events};
#[cfg(verus_keep_ghost)]
use super::chain::{closed, lemma_behind_closed};
#[cfg(verus_keep_ghost)]
use super::{
    May, Shape, Stage, alike, all_alike, arranged, asked, behind, event_of, events, fit, flows,
    in_turn, sits, sound,
};

verus! {

// ---- A flow is the same under the text of another query
/// What a row is, and the event it makes, hold of the columns and the row, and not of the text
/// of the query: only a box is told that text, and no field of an event asks one.
pub proof fn lemma_text_free(g: Ground, q1: Text, q2: Text, cols: Layout, row: Record)
    ensures
        sound(g, q1, cols, row) == sound(g, q2, cols, row),
        event_of(g, q1, cols, row) =~= event_of(g, q2, cols, row),
{
    let (a, b) = (asked(g, q1, cols, row), asked(g, q2, cols, row));
    assert forall|name: Text| #[trigger] field(a, name) == field(b, name) by {}
    assert forall|name: Text| #[trigger]
        event_of(g, q1, cols, row)(name) == event_of(g, q2, cols, row)(name) by {
        assert(field(a, name) == field(b, name));
    }
}

/// A table that a shape's events may stand in is one that those of the same shape with the text
/// of another query may.
proof fn lemma_sits_text(g: Ground, s: Shape, q: Text, may: May, rows: Table)
    requires
        sits(g, s, may, rows),
    ensures
        sits(g, Shape { query: q, ..s }, may, rows),
{
    let t = Shape { query: q, ..s };
    assert forall|i: int| 0 <= i < rows.len() implies fit(g, t, (#[trigger] rows[i]).row) by {
        lemma_text_free(g, s.query, q, s.cols, rows[i].row);
        assert(fit(g, s, rows[i].row));
    }
    assert(events(g, t, rows) =~= events(g, s, rows)) by {
        assert forall|i: int| 0 <= i < rows.len() implies #[trigger] events(g, t, rows)[i]
            =~= events(g, s, rows)[i] by {
            lemma_text_free(g, s.query, q, s.cols, rows[i].row);
        }
    }
    let o = choose|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order);
    assert(in_turn(g, t.by, rows, o));
    assert forall|order: Seq<int>| #[trigger] in_turn(g, t.by, rows, order) implies may(
        g,
        arranged(events(g, t, rows), order),
    ) by {
        assert(in_turn(g, s.by, rows, order));
    }
}

/// What a plan that is a flow gives holds of any table whose rows are such, of a stronger
/// shape.
proof fn lemma_table_stronger(
    j: formal::Json,
    names: Names,
    p: spec_fn(Ground, Table) -> bool,
    q: spec_fn(Ground, Table) -> bool,
)
    requires
        table_of(j, names, p),
        forall|g: Ground, rows: Table| p(g, rows) ==> #[trigger] q(g, rows),
    ensures
        table_of(j, names, q),
{
    reveal(table_of);
}

/// A plan that is a flow of a shape is one of the same shape with the text of another query.
pub proof fn lemma_flows_text(j: formal::Json, names: Names, s: Shape, q: Text, may: May)
    requires
        flows(j, names, s, may),
    ensures
        flows(j, names, Shape { query: q, ..s }, may),
{
    let t = Shape { query: q, ..s };
    let p = |g: Ground, rows: Table| sits(g, s, may, rows);
    let r = |g: Ground, rows: Table| sits(g, t, may, rows);
    assert forall|g: Ground, rows: Table| p(g, rows) implies #[trigger] r(g, rows) by {
        lemma_sits_text(g, s, q, may, rows);
    }
    lemma_table_stronger(j, names, p, r);
}

// ---- Stages one after another
/// What may be behind some stages, from the events that one run starts with, is what may be behind
/// them from any of the events that a flow may have.
proof fn lemma_from_each(was: May, stages: Seq<Stage>, g: Ground, a: Events)
    requires
        closed(was),
    ensures
        one_after_another(was, stages)(g, a) <==> exists|b: Events|
            was(g, b) && #[trigger] one_after_another(starts(g, b), stages)(g, a),
    decreases stages.len(),
{
    reveal_with_fuel(one_after_another, 2);
    if stages.len() == 0 {
        if was(g, a) {
            let b = a;
            lemma_alike_self(a);
            assert(was(g, b) && one_after_another(starts(g, b), stages)(g, a));
        }
        if exists|b: Events| was(g, b) && #[trigger] one_after_another(starts(g, b), stages)(g, a) {
            let b = choose|b: Events|
                was(g, b) && #[trigger] one_after_another(starts(g, b), stages)(g, a);
            assert(all_alike(b, a));
            assert(was(g, a));
        }
    } else {
        let (t, x) = (stages.drop_last(), stages.last());
        if one_after_another(was, stages)(g, a) {
            let (b1, m1) = choose|b1: Events, m1: Events| #[trigger]
                one_after_another(was, t)(g, b1) && #[trigger] x(g, b1, m1) && all_alike(m1, a);
            lemma_from_each(was, t, g, b1);
            let b = choose|b: Events|
                was(g, b) && #[trigger] one_after_another(starts(g, b), t)(g, b1);
            assert(one_after_another(starts(g, b), t)(g, b1) && x(g, b1, m1) && all_alike(m1, a));
            assert(one_after_another(starts(g, b), stages)(g, a));
            assert(was(g, b) && one_after_another(starts(g, b), stages)(g, a));
        }
        if exists|b: Events| was(g, b) && #[trigger] one_after_another(starts(g, b), stages)(g, a) {
            let b = choose|b: Events|
                was(g, b) && #[trigger] one_after_another(starts(g, b), stages)(g, a);
            let (b1, m1) = choose|b1: Events, m1: Events| #[trigger]
                one_after_another(starts(g, b), t)(g, b1) && #[trigger] x(g, b1, m1) && all_alike(
                    m1,
                    a,
                );
            lemma_from_each(was, t, g, b1);
            assert(one_after_another(was, t)(g, b1));
            assert(one_after_another(was, t)(g, b1) && x(g, b1, m1) && all_alike(m1, a));
            assert(one_after_another(was, stages)(g, a));
        }
    }
}

/// Two events that are alike a third are alike.
proof fn lemma_alike_through(a: Event, b: Event, c: Event)
    requires
        alike(a, b),
        alike(b, c),
    ensures
        alike(a, c),
{
    assert forall|n: Text| n.len() > 0 implies #[trigger] a(n) == c(n) by {
        assert(a(n) == b(n));
        assert(b(n) == c(n));
    }
}

/// Events that are alike field by field are so of themselves.
proof fn lemma_alike_self(a: Events)
    ensures
        all_alike(a, a),
{
    assert forall|i: int| 0 <= i < a.len() implies alike(#[trigger] a[i], a[i]) by {}
}

/// What is behind a flow's stages, taken one after another, is what is behind the one stage
/// that runs them ([`piped`]), where what a flow may be does not tell apart events that are
/// alike.
pub proof fn lemma_after_another_piped(was: May, stages: Seq<Stage>)
    requires
        closed(was),
    ensures
        one_after_another(was, stages) =~= behind(was, piped(stages)),
{
    reveal_with_fuel(one_after_another, 2);
    assert forall|g: Ground, a: Events| #[trigger]
        one_after_another(was, stages)(g, a) == behind(was, piped(stages))(g, a) by {
        lemma_from_each(was, stages, g, a);
        if stages.len() == 0 {
            if was(g, a) {
                lemma_alike_self(a);
                assert(piped(stages)(g, a, a));
            }
            if behind(was, piped(stages))(g, a) {
                let (before, made) = choose|before: Events, made: Events| #[trigger]
                    was(g, before) && #[trigger] piped(stages)(g, before, made) && all_alike(
                        made,
                        a,
                    );
                assert(all_alike(before, a)) by {
                    assert forall|i: int| 0 <= i < before.len() implies alike(
                        #[trigger] before[i],
                        a[i],
                    ) by {
                        lemma_alike_through(before[i], made[i], a[i]);
                    }
                }
                assert(was(g, a));
            }
        } else {
            let x = stages.last();
            if exists|b: Events|
                was(g, b) && #[trigger] one_after_another(starts(g, b), stages)(g, a) {
                let b = choose|b: Events|
                    was(g, b) && #[trigger] one_after_another(starts(g, b), stages)(g, a);
                lemma_alike_self(a);
                assert(piped(stages)(g, b, a));
            }
            if behind(was, piped(stages))(g, a) {
                let (before, made) = choose|before: Events, made: Events| #[trigger]
                    was(g, before) && #[trigger] piped(stages)(g, before, made) && all_alike(
                        made,
                        a,
                    );
                let from = starts(g, before);
                lemma_behind_closed(one_after_another(from, stages.drop_last()), x);
                assert(one_after_another(from, stages)(g, made));
                assert(one_after_another(from, stages)(g, a));
            }
        }
    }
}

} // verus!
