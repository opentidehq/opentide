//! What a run with a box must meet is met by one that meets the rest: of `makeresults` and a macro
//! that nobody gave, some run of Splunk's is within what the theorem takes for granted.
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
use opentide_semantics::meaning::{World, present_rows};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::{Module, Predicate};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, listed};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::boxed::boxes_answer;
#[cfg(verus_keep_ghost)]
use super::covers_whole::{its_env, its_run, lemma_its_splunk};
#[cfg(verus_keep_ghost)]
use super::flows::as_splunk;
#[cfg(verus_keep_ghost)]
use super::held::Whole;
#[cfg(verus_keep_ghost)]
use super::plain::{Does, Pipeline};
#[cfg(verus_keep_ghost)]
use super::whole::{has_box, lemma_no_list, lemma_no_stream, ready};
#[cfg(verus_keep_ghost)]
use crate::told::plans::ground;

verus! {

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
    // Each box that promises nothing answers with no value, which has no row.
    let e = Env {
        boxes: |a: Ask|
            if a.call.holds is None {
                Reply::Gives(Value::Missing)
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
    assert(may_answer(m, None, Value::Missing));
    assert forall|a: Ask| #[trigger] (w.env.boxes)(a) is Gives implies may_answer(
        m,
        a.call.holds,
        (w.env.boxes)(a)->Gives_0,
    ) by {}
    assert forall|a: Ask, b: Ask| #![trigger (w.env.boxes)(a), (w.env.boxes)(b)] must_agree(
        a,
        b,
    ) implies (w.env.boxes)(a) == (w.env.boxes)(b) by {}
    assert(admits(m, w.env));
    assert(listed(Value::Missing) == seq![Value::Missing]);
    assert(super::meaning::values::known::answers_as_splunk(w.env));
    assert(super::expression::answers_no_span(w.env));
    lemma_its_splunk(w, e);
    let g = ground(w);
    assert(boxes_answer(g, whole)) by {
        assert forall|a: Ask| a.call.holds is None implies (#[trigger] (g.env.boxes)(
            a,
        ) matches Reply::Gives(v) && present_rows(v).len() == 0) by {
            reveal_with_fuel(Seq::filter, 2);
            assert(present_rows(Value::Missing) =~= Seq::<Value>::empty());
        }
    }
    lemma_no_list(g, whole, of);
    lemma_no_stream(g, whole, of);
    assert(super::whole::first_within(g, whole, of.stages@[0]));
    assert(super::whole::later_within(g, whole, of));
    assert(has_box(of));
    assert(ready(g, whole, of));
}

} // verus!
