//! What a run with a box must meet is met by one that meets the rest: of `makeresults` and a macro
//! that nobody gave, and of `index=main a=b | `m` | `n``, which is told of as a whole, some run of
//! Splunk's is within what the theorem takes for granted. Each box of these runs that stands for a
//! stage gives a row.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Env, Reply};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{
    admits, an_answer, blank, lemma_some_environment_is_admitted, may_answer, must_agree, nowhere,
    vouched,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, columns_of, present_rows};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::{Module, Predicate};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::begun::first_ready;
#[cfg(verus_keep_ghost)]
use super::boxed::{box_cols, boxes_answer, is_boxed};
#[cfg(verus_keep_ghost)]
use super::cells::{cell, is_plain_row, lemma_reads_itself};
#[cfg(verus_keep_ghost)]
use super::covers_whole::{
    is_first, its_env, its_run, lemma_first_ready, lemma_its_splunk, lemma_its_terms,
};
#[cfg(verus_keep_ghost)]
use super::expression::fields_as_splunk;
#[cfg(verus_keep_ghost)]
use super::flows::as_splunk;
#[cfg(verus_keep_ghost)]
use super::flows::{asks_of, is_row, rows_in};
#[cfg(verus_keep_ghost)]
use super::held::{Whole, is_flat, laid_out};
#[cfg(verus_keep_ghost)]
use super::laid::lays_out;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::on_row;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, run};
#[cfg(verus_keep_ghost)]
use super::meaning::{field, place_of, read};
#[cfg(verus_keep_ghost)]
use super::plain::{Does, Pipeline};
#[cfg(verus_keep_ghost)]
use super::staged::{in_reach, table_in_reach};
#[cfg(verus_keep_ghost)]
use super::whole::{
    asks_no_list, first_within, follows_box, has_box, later_within, lemma_no_list, lemma_no_stream,
    ready, streams, told_at, told_whole,
};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::as_map;

verus! {

/// The row that a stage's box gives: `b="c"`.
spec fn a_row() -> Record {
    seq![("b"@, Value::Str("c"@))]
}

/// What a box that promises nothing of its answer gives in these runs: a stage's a table of one
/// row, a value's nothing.
spec fn gives_a_row(a: Ask) -> Value {
    if a.call.reads is Args {
        Value::Missing
    } else {
        Value::Map(a_row())
    }
}

/// A run of Splunk's in which each box of a stage gives a row.
#[verifier::spinoff_prover]
proof fn lemma_answering_boxes(m: Module) -> (w: World)
    ensures
        w.module == m,
        w.left >= m.plans.dom().len(),
        w.run == its_run(),
        admits(m, w.env),
        as_splunk(ground(w)),
        forall|a: Ask|
            a.call.holds is None ==> #[trigger] (w.env.boxes)(a) == Reply::Gives(gives_a_row(a)),
{
    let e = Env {
        boxes: |a: Ask|
            if a.call.holds is None {
                Reply::Gives(gives_a_row(a))
            } else {
                Reply::Gives(an_answer(m, a.call.holds))
            },
        ..blank()
    };
    let w = World { module: m, env: its_env(e), run: its_run(), left: m.plans.dom().len() };
    lemma_some_environment_is_admitted(m);
    assert forall|holds: Option<Box<Predicate>>| holds is Some implies may_answer(
        m,
        holds,
        #[trigger] an_answer(m, holds),
    ) by {
        let p = holds->Some_0;
        if exists|v: Value| #[trigger] vouched(nowhere(m), *p, v) {
            let v = choose|v: Value| #[trigger] vouched(nowhere(m), *p, v);
            assert(may_answer(m, holds, v));
        } else {
            assert(may_answer(m, holds, Value::Missing));
        }
    }
    assert forall|a: Ask| #[trigger] (w.env.boxes)(a) is Gives implies may_answer(
        m,
        a.call.holds,
        (w.env.boxes)(a)->Gives_0,
    ) by {}
    assert forall|a: Ask, b: Ask|
        #![trigger (w.env.boxes)(a), (w.env.boxes)(b)]
        must_agree(a, b) implies (w.env.boxes)(a) == (w.env.boxes)(b) by {}
    assert(admits(m, w.env));
    assert(listed(Value::Missing) == seq![Value::Missing]);
    assert(super::meaning::values::known::answers_as_splunk(w.env));
    assert(super::expression::answers_no_span(w.env));
    lemma_its_splunk(w, e);
    w
}

/// Each box gives rows as Splunk has them, and a stage's gives one.
#[verifier::spinoff_prover]
proof fn lemma_boxes_answer(g: Ground, whole: Whole)
    requires
        forall|a: Ask|
            a.call.holds is None ==> #[trigger] (g.env.boxes)(a) == Reply::Gives(gives_a_row(a)),
    ensures
        boxes_answer(g, whole),
        present_rows(Value::Map(a_row())) == seq![Value::Map(a_row())],
{
    reveal_with_fuel(Seq::filter, 2);
    let it = Value::Map(a_row());
    assert(listed(it) == seq![it]);
    assert(seq![it].drop_last() =~= Seq::<Value>::empty());
    assert(present_rows(it) =~= seq![it]);
    assert(columns_of(it) == a_row());
    assert(seq![Value::Missing].drop_last() =~= Seq::<Value>::empty());
    assert(present_rows(Value::Missing) =~= Seq::<Value>::empty());
    lemma_a_row(g, whole);
}

/// The row is one of Splunk's.
#[verifier::spinoff_prover]
proof fn lemma_a_row(g: Ground, whole: Whole)
    ensures
        is_row(g, whole, box_cols(), a_row()),
{
    let (row, c) = (a_row(), Value::Str("c"@));
    reveal_with_fuel(as_map, 2);
    assert(row.drop_last() =~= Seq::<(Text, Value)>::empty());
    assert(as_map(row) == Map::<Text, Value>::empty().insert("b"@, c));
    assert forall|name: Text| (#[trigger] cell(row, name)) == c || cell(row, name) is Missing by {
        if as_map(row).contains_key(name) {
            assert(as_map(row)[name] == c);
        }
    }
    assert(listed(c) == seq![c]);
    assert(listed(Value::Missing) == seq![Value::Missing]);
    assert(is_plain_row(row)) by {
        assert forall|name: Text| #[trigger] as_map(row).contains_key(name) implies is_flat(
            one(as_map(row)[name]),
        ) by {
            assert(cell(row, name) == as_map(row)[name]);
            assert(as_map(row)[name] == c);
        }
    }
    let on = on_row(asks_of(g, whole), box_cols(), row);
    assert forall|at: Text| #[trigger]
        read(on, at) == one(cell(row, at)) && is_flat(read(on, at)) && (read(on, at) == c || read(
            on,
            at,
        ) is Missing) by {
        lemma_reads_itself(row, at);
        assert(cell(row, at) == c || cell(row, at) is Missing);
    }
    assert(laid_out(on));
    assert(fields_as_splunk(on)) by {
        assert forall|name: Text|
            super::expression::as_splunk_holds(#[trigger] field(on, name)) by {
            assert(field(on, name) == read(on, place_of(on.cols, name)));
        }
    }
}

#[verifier::spinoff_prover]
proof fn check_some_run_with_a_box(m: Module, whole: Whole, of: Pipeline)
    requires
        of.stages@.len() == 2,
        of.stages@[0].does == Does::Makeresults(false),
        of.stages@[1].does is Macro,
    ensures
        exists|w: World|
            {
                &&& w.module == m
                &&& admits(m, w.env)
                &&& as_splunk(ground(w))
                &&& #[trigger] ready(ground(w), whole, of)
            },
{
    let w = lemma_answering_boxes(m);
    let g = ground(w);
    lemma_boxes_answer(g, whole);
    lemma_no_list(g, whole, of);
    lemma_no_stream(g, whole, of);
    assert(super::whole::first_within(g, whole, of.stages@[0]));
    assert(super::whole::later_within(g, whole, of));
    assert(has_box(of));
    assert(ready(g, whole, of));
}

// ---- After a search
/// Whether a search is `index=main a=b | `m` | `n``.
spec fn is_boxed_twice(of: Pipeline) -> bool {
    &&& of.stages@.len() == 3
    &&& of.stages@[0].does matches Does::Search(Some(search)) && is_first(search)
    &&& of.stages@[1].does is Macro && of.stages@[1].name@ == "`m`"@
    &&& of.stages@[2].does is Macro && of.stages@[2].name@ == "`n`"@
}

/// Something is said of a box after a box.
#[verifier::spinoff_prover]
proof fn check_boxes_told(of: Pipeline)
    requires
        is_boxed_twice(of),
    ensures
        told_whole(of),
{
    reveal_strlit("`m`");
    reveal_strlit("`n`");
    reveal_strlit("chart");
    assert("`m`"@.len() == 3 && "`n`"@.len() == 3 && "chart"@.len() == 5);
    assert forall|i: int| 0 <= i < of.stages@.len() implies #[trigger] told_at(of, i) by {
        if i == 0 {
            if let Does::Search(Some(search)) = of.stages@[0].does {
                lemma_its_terms(search);
            }
        } else if i == 1 {
            assert(!follows_box(of, 1));
        } else {
            assert(i == 2);
            assert(is_boxed(of.stages@[1]));
            assert(follows_box(of, 2));
        }
    }
    assert(lays_out(of.stages@[1]));
}

/// The run of [`covers_whole`](super::covers_whole), with boxes that give a row, is within what
/// it is proved for.
#[verifier::spinoff_prover]
proof fn lemma_boxes_ready(g: Ground, whole: Whole, of: Pipeline)
    requires
        is_boxed_twice(of),
        g.run == its_run(),
        forall|a: Ask|
            a.call.holds is None ==> #[trigger] (g.env.boxes)(a) == Reply::Gives(gives_a_row(a)),
    ensures
        ready(g, whole, of),
{
    hide(asks_of);
    hide(run);
    hide(rows_in);
    hide(its_run);
    hide(first_ready);
    hide(boxes_answer);
    lemma_boxes_answer(g, whole);
    assert(first_within(g, whole, of.stages@[0])) by {
        if let Does::Search(Some(search)) = of.stages@[0].does {
            lemma_first_ready(g, whole, search);
        }
    }
    assert(later_within(g, whole, of)) by {
        let s = asks_of(g, whole);
        assert forall|n: nat, f: Flow| #[trigger]
            run(s, of, n, f) && 0 < n < of.stages@.len() && rows_in(g, whole, f) implies {
            &&& forall|i: int|
                0 <= i < f.rows.len() ==> in_reach(
                    s,
                    f.cols,
                    of.stages@[n as int],
                    #[trigger] f.rows[i],
                )
            &&& table_in_reach(s, f.cols, of.stages@[n as int], f.rows)
        } by {
            assert(n == 1 || n == 2);
        }
    }
    assert forall|n: nat| 0 < n < of.stages@.len() implies #[trigger] asks_no_list(
        of.stages@[n as int],
    ) by {
        assert(n == 1 || n == 2);
    }
    lemma_no_list(g, whole, of);
    assert forall|n: nat| 0 < n < of.stages@.len() implies !streams(
        #[trigger] of.stages@[n as int],
    ) by {
        assert(n == 1 || n == 2);
    }
    lemma_no_stream(g, whole, of);
}

/// Something is said of `index=main a=b | `m` | `n``, and some run of Splunk's is within what it
/// is proved for.
#[verifier::spinoff_prover]
proof fn check_some_run_with_two_boxes(m: Module, whole: Whole, of: Pipeline)
    requires
        is_boxed_twice(of),
    ensures
        told_whole(of),
        exists|w: World|
            {
                &&& w.module == m
                &&& w.left >= m.plans.dom().len()
                &&& admits(m, w.env)
                &&& as_splunk(ground(w))
                &&& #[trigger] ready(ground(w), whole, of)
            },
{
    hide(ready);
    hide(told_whole);
    hide(is_boxed_twice);
    hide(admits);
    hide(as_splunk);
    hide(its_run);
    check_boxes_told(of);
    let w = lemma_answering_boxes(m);
    assert(ground(w).run == w.run && ground(w).env == w.env);
    lemma_boxes_ready(ground(w), whole, of);
}

} // verus!
