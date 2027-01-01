//! That a run whose window Splunk refuses exists: what [`super::whole`] says of one is not said of
//! nothing.
//!
//! The search is `index=main a=b earliest=2 latest=1 | where x=1`, whose start is after its end.
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Module;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, leading};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::begun::refuses;
#[cfg(verus_keep_ghost)]
use super::covers_whole::{
    check_told_any, has_its_terms, is_it_within, its_env, its_now, its_run, lemma_its_splunk,
    lemma_its_terms, lemma_some_env,
};
#[cfg(verus_keep_ghost)]
use super::flows::{as_splunk, asks_of};
#[cfg(verus_keep_ghost)]
use super::held::Whole;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{fails, of_events, on_row};
#[cfg(verus_keep_ghost)]
use super::meaning::{On, terms};
#[cfg(verus_keep_ghost)]
use super::plain::{Does, Pipeline, Search};
#[cfg(verus_keep_ghost)]
use super::times::reachable;
#[cfg(verus_keep_ghost)]
use super::whole::{first_of, stages_stop, told_any};
#[cfg(verus_keep_ghost)]
use super::windowed::answers_bound;
#[cfg(verus_keep_ghost)]
use crate::told::plans::ground;

verus! {

// ---- The search
/// Whether the window of a search is `earliest=2 latest=1`.
spec fn is_backwards(of: Search) -> bool {
    &&& of.times@.len() == 2
    &&& of.times@[0].word@ == "earliest"@ && of.times@[0].value@ == "2"@
    &&& of.times@[1].word@ == "latest"@ && of.times@[1].value@ == "1"@
}

/// Whether a search is `index=main a=b earliest=2 latest=1 | where x=1`.
spec fn is_refused(of: Pipeline) -> bool {
    &&& is_it_within(of)
    &&& of.stages@[0].does matches Does::Search(Some(search)) && is_backwards(search)
}

/// It is a search that the theorem is of, and each of its stages stops where the one before does.
proof fn check_refused_told(of: Pipeline)
    requires
        is_refused(of),
    ensures
        told_any(of),
        stages_stop(of, of.stages@.len()),
{
    check_told_any(of);
}

// ---- The window
/// A digit is the second since the epoch that it says.
#[verifier::spinoff_prover]
proof fn lemma_a_second(on: On, value: Seq<char>, n: int)
    requires
        on.now == its_now(),
        value == "1"@ && n == 1 || value == "2"@ && n == 2,
    ensures
        terms::moment(on, value) == Some(n * terms::nanos()),
        reachable(on, value),
        !terms::all_time(value),
{
    reveal_strlit("1");
    reveal_strlit("2");
    reveal_strlit("now");
    reveal_strlit("now()");
    reveal_with_fuel(terms::without_white_behind, 2);
    reveal_with_fuel(leading, 2);
    reveal_with_fuel(digits_value, 2);
    assert(value.len() == 1 && "now"@.len() == 3 && "now()"@.len() == 5);
    assert(value.skip(1).len() == 0 && value.drop_last().len() == 0);
    assert(terms::without_white_behind(value) == value);
}

/// Splunk refuses the window, and its ends are times.
#[verifier::spinoff_prover]
proof fn lemma_backwards(on: On, of: Search)
    requires
        on.now == its_now(),
        has_its_terms(of),
        is_backwards(of),
    ensures
        terms::window_fails(on, of, false),
        answers_bound(on, of, false),
        forall|i: int|
            0 <= i < of.times@.len() ==> reachable(on, (#[trigger] of.times@[i]).value@),
{
    hide(terms::moment);
    hide(reachable);
    hide(terms::all_time);
    hide(terms::refused);
    hide(terms::window_replaced);
    lemma_a_second(on, "2"@, 2);
    lemma_a_second(on, "1"@, 1);
    assert("earliest"@ != "latest"@) by {
        reveal_strlit("earliest");
        reveal_strlit("latest");
        assert("earliest"@.len() == 8 && "latest"@.len() == 6);
    }
    assert forall|i: int| 0 <= i < of.times@.len() implies terms::known_word(
        (#[trigger] of.times@[i]).word@,
    ) by {
        assert(i == 0 || i == 1);
    }
    lemma_its_terms(of);
    reveal_with_fuel(terms::counting, 3);
    assert(terms::window_from(on, of, false) == Some(Value::Time(2 * terms::nanos())));
    assert(terms::window_to(on, of, false) == Some(Value::Time(1 * terms::nanos())));
    assert(terms::start_after_end(on, of, false));
}

// ---- The run
/// Splunk refuses the search in the run, and by its written meaning the search fails there.
#[verifier::spinoff_prover]
proof fn lemma_run_refused(w: World, whole: Whole, of: Pipeline)
    requires
        is_refused(of),
        w.run == its_run(),
        as_splunk(ground(w)),
    ensures
        refuses(ground(w), whole, first_of(of)),
        fails(asks_of(ground(w), whole), of),
{
    hide(as_splunk);
    hide(terms::window_fails);
    hide(answers_bound);
    hide(reachable);
    let on = on_row(asks_of(ground(w), whole), of_events(), Seq::empty());
    lemma_backwards(on, first_of(of));
}

/// Some run is refused, for any module: one that the theorem says the module stops.
#[verifier::spinoff_prover]
proof fn check_some_refusal(m: Module, whole: Whole, of: Pipeline)
    requires
        is_refused(of),
    ensures
        exists|w: World|
            {
                &&& w.module == m
                &&& w.left >= m.plans.dom().len()
                &&& admits(m, w.env)
                &&& #[trigger] refuses(ground(w), whole, first_of(of))
                &&& fails(asks_of(ground(w), whole), of)
            },
{
    hide(fails);
    hide(refuses);
    hide(asks_of);
    hide(admits);
    hide(as_splunk);
    hide(ground);
    hide(its_run);
    hide(its_env);
    hide(is_refused);
    hide(super::meaning::values::known::answers_as_splunk);
    hide(super::expression::answers_no_span);
    let e = lemma_some_env(m);
    let w = World { module: m, env: its_env(e), run: its_run(), left: m.plans.dom().len() };
    lemma_its_splunk(w, e);
    lemma_run_refused(w, whole, of);
}

} // verus!
