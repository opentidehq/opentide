//! What a `sequence` is told: its options and its steps', each taken once,
//! and the slots they make (specs/mir.md, "Sequences").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::given::lemma_some_env;
#[cfg(verus_keep_ghost)]
use crate::given::{are_open, lemma_asks_open, lemma_open_both};
#[cfg(verus_keep_ghost)]
use crate::held::{all_held, lemma_each_step, lemma_plan, lemma_sequence_opens, lemma_step_opens};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{taken, taken_if};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, missing_key, often, sequence_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{Part, open_if, open_in, opens, plan, some_steps};
#[cfg(verus_keep_ghost)]
use opentide_semantics::sequence::{self as formal, SequenceOf, Slot};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value as Means;
use opentide_semantics::words::{Edge, Edges, ListKey, MissingKey, PickKind, StepTies};

#[cfg(verus_keep_ghost)]
use crate::apart::end_of as limit_of;
use crate::budget::Budget;
use crate::by_key::how_missing;
#[cfg(verus_keep_ghost)]
use crate::by_key::missing_if;
#[cfg(verus_keep_ghost)]
use crate::fits::{sequence_over, step_over, steps_over, until_over};
#[cfg(verus_keep_ghost)]
use crate::given::lacking;
use crate::given::{Ended, Lacks};
#[cfg(verus_keep_ghost)]
use crate::grouping::ints_of;
#[cfg(verus_keep_ghost)]
use crate::hunt::slots_of;
use crate::hunt::{Limits, Slotted};
use crate::module::{Choice, Plan, Step};
#[cfg(verus_keep_ghost)]
use crate::occurred::lemma_filtered_same;
#[cfg(verus_keep_ghost)]
use crate::option::{chosen_if, span_of_if};
use crate::option::{limit_above, span, word, word_if};
use crate::scope::Here;
#[cfg(verus_keep_ghost)]
use crate::scope::suits;
#[cfg(verus_keep_ghost)]
use crate::table::{Line, lines_of};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::view::{chosen, module_of, plan_of, span_of, step_of, steps_of};

/// The options of a `sequence`, taken.
#[verus_verify]
pub(crate) struct Told {
    /// Those of its steps.
    pub(crate) limits: Vec<Limits>,
    /// How many times each step stands.
    pub(crate) times: Vec<u64>,
    /// Whether the steps come in their order.
    pub(crate) in_order: bool,
    /// Whether one row may fill several steps.
    pub(crate) reuse: bool,
    /// How tied rows stand.
    pub(crate) ties: StepTies,
    /// The longest from the first row to the last.
    pub(crate) within: Option<Value>,
    /// What a time equal to it does.
    pub(crate) edge: Option<Edge>,
    /// Whether the ends count as between for `until`, where there is one.
    pub(crate) edges: Option<Edges>,
    /// Whether `within` must have passed.
    pub(crate) settled: bool,
    /// Which occurrences are output.
    pub(crate) pick: PickKind,
    /// What a missing key does, and a key of several values.
    pub(crate) how: (MissingKey, ListKey),
}

verus! {

/// A longest time, taken.
spec fn longest(f: World, within: Option<Choice<i64>>) -> Option<Means> {
    match within {
        Some(within) => Some(Means::Duration(taken(f.env, span_of(within)))),
        None => None,
    }
}

/// Whether these are the options of a step.
spec fn are_limits(f: World, of: Step, l: Limits) -> bool {
    &&& longest(f, of.within) == limit_of(l.within)
    &&& taken_if(f.env, chosen_if(of.edge)) == l.edge
    &&& taken_if(f.env, chosen_if(of.ties)) == l.ties
}

/// Whether a sequence has these options.
pub open(crate) spec fn has_told(q: SequenceOf, p: Plan, t: Told) -> bool {
    &&& q.steps.len() == t.limits@.len()
    &&& forall|i: int|
        0 <= i < t.limits@.len() ==> {
            let of = #[trigger] q.steps[i];
            &&& of.within == limit_of(t.limits@[i].within)
            &&& of.edge == t.limits@[i].edge
            &&& of.ties == t.limits@[i].ties
        }
    &&& has_times(q, p, t.times@)
    &&& q.in_order == t.in_order
    &&& q.reuse == t.reuse
    &&& q.ties == t.ties
    &&& q.within == limit_of(t.within)
    &&& q.edge == t.edge
    &&& match (q.until, t.edges) {
        (Some(a), Some(b)) => a.2 == b,
        (None, None) => true,
        _ => false,
    }
    &&& q.settled == t.settled
    &&& q.pick == t.pick
    &&& q.missing == t.how.0
    &&& q.list == t.how.1
}

/// Whether its steps stand so often, and are forbidden as the plan says.
pub open(crate) spec fn has_times(q: SequenceOf, p: Plan, times: Seq<u64>) -> bool {
    p matches Plan::Sequence { steps, .. } && {
        &&& q.steps.len() == steps@.len()
        &&& q.times.len() == steps@.len()
        &&& times.len() == steps@.len()
        &&& forall|i: int|
            0 <= i < steps@.len() ==> (#[trigger] q.steps[i]).forbid == steps@[i].forbid
                && q.times[i] == times[i]
    }
}

/// Whether the `sequence` has these options in every world, whatever its rows.
#[verifier::opaque]
pub open(crate) spec fn is_told(w: Here, p: Plan, t: Told) -> bool {
    forall|f: World, lines: Seq<Vec<Line>>, last: Seq<Line>|
        suits(w, f) ==> has_told(#[trigger] sequence_over(lines, last, p, f), p, t)
}

} // verus!

/// A longest time, where there is one.
#[verus_spec(r =>
    requires
        are_open(*w.env, open_if(span_of_if(*c))),
    ensures
        match r {
            Ok(r) => forall|f: World| #[trigger] suits(*w, f) ==> longest(f, *c) == limit_of(r),
            Err(Ended::Lacks(what)) => lacking(*w.env, what),
            Err(_) => false,
        },
)]
fn within_of(w: &Here<'_>, c: &Option<Choice<i64>>) -> Result<Option<Value>, Ended> {
    match c {
        Some(c) => Ok(Some(Value::Duration(span(w.env, c)?))),
        None => Ok(None),
    }
}

/// The options of a step.
#[verus_spec(r =>
    requires
        are_open(*w.env, opens(Part::Step(step_of(*of)))),
    ensures
        match r {
            Ok(r) => forall|f: World| #[trigger] suits(*w, f) ==> are_limits(f, *of, r),
            Err(Ended::Lacks(what)) => lacking(*w.env, what),
            Err(_) => false,
        },
)]
fn limits_of(w: &Here<'_>, of: &Step) -> Result<Limits, Ended> {
    proof! { broadcast use lemma_open_both; }
    Ok(Limits {
        within: within_of(w, &of.within)?,
        edge: word_if(w.env, &of.edge)?,
        ties: word_if(w.env, &of.ties)?,
    })
}

/// How many times a step stands.
#[verus_spec(r =>
    requires
        are_open(*w.env, opens(Part::Step(step_of(*of)))),
        formed::at_least_one(step_of(*of).times),
    ensures
        match r {
            Ok(r) => forall|f: World| #[trigger] suits(*w, f) ==> often(f.env, step_of(*of).times) == r,
            Err(Ended::Lacks(what)) => lacking(*w.env, what),
            Err(_) => false,
        },
)]
fn times_of(w: &Here<'_>, of: &Step) -> Result<u64, Ended> {
    proof! { broadcast use lemma_open_both; }
    let n = limit_above(w.env, &of.times)?;
    proof! {
        reveal(formed::at_least_one);
        let e = lemma_some_env(*w.env);
        assert(taken(e, step_of(*of).times) > 0);
    }
    Ok(n)
}

/// The options of all steps, and how many times each stands.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, some_steps(steps_of(*steps))),
    ensures
        match r {
            Ok((limits, times)) => limits@.len() == steps@.len() && times@.len() == steps@.len()
                && forall|f: World, i: int| #![trigger suits(*w, f), steps@[i]]
                suits(*w, f) && 0 <= i < steps@.len() ==> are_limits(f, steps@[i], limits@[i])
                    && often(f.env, step_of(steps@[i]).times) == times@[i],
            Err(Ended::Lacks(what)) => lacking(*w.env, what),
            Err(_) => false,
        },
)]
fn all_limits(w: &Here<'_>, steps: &Vec<Step>) -> Result<(Vec<Limits>, Vec<u64>), Ended> {
    let mut limits: Vec<Limits> = Vec::with_capacity(steps.len());
    let mut times: Vec<u64> = Vec::with_capacity(steps.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, some_steps(steps_of(*steps))),
            i <= steps@.len(),
            limits@.len() == i,
            times@.len() == i,
            forall|f: World, k: int| #![trigger suits(*w, f), steps@[k]]
                suits(*w, f) && 0 <= k < i ==> are_limits(f, steps@[k], limits@[k])
                    && often(f.env, step_of(steps@[k]).times) == times@[k],
        decreases steps@.len() - i,
    ))]
    while i < steps.len() {
        proof! {
            lemma_step_opens(*w, *steps, i as int);
            lemma_each_step(module_of(*w.module), *steps, i as int);
        }
        limits.push(limits_of(w, &steps[i])?);
        times.push(times_of(w, &steps[i])?);
        i += 1;
    }
    Ok((limits, times))
}

verus! {

/// Whether these are the options that a world takes, one by one.
spec fn takes(f: World, p: Plan, t: Told) -> bool {
    p matches Plan::Sequence {
        steps,
        in_order,
        reuse,
        ties,
        within,
        edge,
        until,
        settled,
        pick,
        missing,
        list,
        ..
    } && {
        &&& t.limits@.len() == steps@.len()
        &&& t.times@.len() == steps@.len()
        &&& forall|i: int|
            #![trigger steps@[i]]
            0 <= i < steps@.len() ==> are_limits(f, steps@[i], t.limits@[i]) && often(
                f.env,
                step_of(steps@[i]).times,
            ) == t.times@[i]
        &&& taken(f.env, chosen(in_order)) == t.in_order
        &&& taken(f.env, chosen(reuse)) == t.reuse
        &&& taken(f.env, chosen(ties)) == t.ties
        &&& longest(f, within) == limit_of(t.within)
        &&& taken_if(f.env, chosen_if(edge)) == t.edge
        &&& match (until, t.edges) {
            (Some(a), Some(b)) => taken(f.env, chosen(a.edges)) == b,
            (None, None) => true,
            _ => false,
        }
        &&& (taken_if(f.env, chosen_if(settled)) == Some(true)) == t.settled
        &&& taken(f.env, chosen(pick)) == t.pick
        &&& missing_key(f, missing_if(missing)) == t.how.0
        &&& taken(f.env, chosen(list)) == t.how.1
    }
}

/// What the `sequence` has in a world, one by one.
#[verifier::spinoff_prover]
proof fn lemma_fields(f: World, p: Plan, lines: Seq<Vec<Line>>, last: Seq<Line>)
    ensures
        p matches Plan::Sequence {
            steps,
            in_order,
            reuse,
            ties,
            within,
            edge,
            settled,
            pick,
            missing,
            list,
            ..
        } ==> {
            let q = sequence_over(lines, last, p, f);
            &&& q.steps == steps_over(lines, p, f)
            &&& q.times == steps_of(steps).map_values(
                |s: opentide_semantics::module::Step| often(f.env, s.times),
            )
            &&& q.until == until_over(last, p, f)
            &&& q.in_order == taken(f.env, chosen(in_order))
            &&& q.reuse == taken(f.env, chosen(reuse))
            &&& q.ties == taken(f.env, chosen(ties))
            &&& q.within == longest(f, within)
            &&& q.edge == taken_if(f.env, chosen_if(edge))
            &&& q.settled == (taken_if(f.env, chosen_if(settled)) == Some(true))
            &&& q.pick == taken(f.env, chosen(pick))
            &&& q.missing == missing_key(f, missing_if(missing))
            &&& q.list == taken(f.env, chosen(list))
        },
{
    reveal(sequence_of);
}

/// What one of its steps has.
#[verifier::spinoff_prover]
proof fn lemma_one_step(f: World, of: Step, l: Limits, rows: opentide_semantics::env::Table)
    requires
        are_limits(f, of, l),
    ensures
        ({
            let q = step_over(f, step_of(of), rows);
            &&& q.within == limit_of(l.within)
            &&& q.edge == l.edge
            &&& q.ties == l.ties
            &&& q.forbid == of.forbid
        }),
{
}

/// A step to the definition.
proof fn lemma_nth(steps: Vec<Step>, i: int)
    requires
        0 <= i < steps@.len(),
    ensures
        steps_of(steps).len() == steps@.len(),
        steps_of(steps)[i] == step_of(steps@[i]),
{
}

/// Then the `sequence` has them, whatever its rows.
#[verifier::spinoff_prover]
proof fn lemma_told(f: World, p: Plan, t: Told, lines: Seq<Vec<Line>>, last: Seq<Line>)
    requires
        takes(f, p, t),
    ensures
        has_told(sequence_over(lines, last, p, f), p, t),
{
    hide(step_over);
    hide(sequence_over);
    hide(step_of);
    hide(plan_of);
    lemma_fields(f, p, lines, last);
    let q = sequence_over(lines, last, p, f);
    if let Plan::Sequence { steps, .. } = p {
        assert forall|i: int| 0 <= i < steps@.len() implies {
            let of = #[trigger] q.steps[i];
            &&& of.within == limit_of(t.limits@[i].within)
            &&& of.edge == t.limits@[i].edge
            &&& of.ties == t.limits@[i].ties
            &&& of.forbid == steps@[i].forbid
            &&& q.times[i] == t.times@[i]
        } by {
            assert(are_limits(f, steps@[i], t.limits@[i]));
            lemma_one_step(f, steps@[i], t.limits@[i], lines_of(lines[i]@));
            assert(q.steps[i] == step_over(f, step_of(steps@[i]), lines_of(lines[i]@)));
            lemma_nth(steps, i);
            assert(q.times[i] == often(f.env, step_of(steps@[i]).times));
        }
    }
}

/// So a `sequence` is told what every world takes.
proof fn lemma_is_told(w: Here, p: Plan, t: Told)
    requires
        forall|f: World| #[trigger] suits(w, f) ==> takes(f, p, t),
    ensures
        is_told(w, p, t),
{
    reveal(is_told);
    assert forall|f: World, lines: Seq<Vec<Line>>, last: Seq<Line>| suits(w, f) implies has_told(
        #[trigger] sequence_over(lines, last, p, f),
        p,
        t,
    ) by {
        lemma_told(f, p, t, lines, last);
    }
}

} // verus!

/// What a `sequence` is told.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Sequence,
    ensures
        match r {
            Ok(r) => is_told(*w, *p, r),
            Err(Ended::Lacks(what)) => lacking(*w.env, what),
            Err(_) => false,
        },
)]
pub(crate) fn told(w: &Here<'_>, p: &Plan) -> Result<Told, Ended> {
    let Plan::Sequence {
        steps,
        in_order,
        reuse,
        ties,
        within,
        edge,
        until,
        settled,
        pick,
        missing,
        list,
        ..
    } = p
    else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! {
        lemma_plan(module_of(*w.module), *p);
        lemma_sequence_opens(*w, *p);
    }
    let (limits, times) = all_limits(w, steps)?;
    let edges = match until {
        Some(until) => Some(word(w.env, &until.edges)?),
        None => None,
    };
    let last = match settled {
        Some(c) => {
            let last = word(w.env, c)?;
            // `check` refuses `true` without `within` where it is written.
            if last && within.is_none() {
                if let Some(id) = any_id(c) {
                    proof! { broadcast use lemma_asks_open; }
                    return Err(Ended::Lacks(Lacks::Fit(id.clone())));
                }
            }
            Some(last)
        }
        None => None,
    };
    let r = Told {
        limits,
        times,
        in_order: word(w.env, in_order)?,
        reuse: word(w.env, reuse)?,
        ties: word(w.env, ties)?,
        within: within_of(w, within)?,
        edge: word_if(w.env, edge)?,
        edges,
        settled: matches!(last, Some(true)),
        pick: word(w.env, pick)?,
        how: (how_missing(w, missing)?, word(w.env, list)?),
    };
    // `check` refuses `pending` without `in_order`, or with `reuse`, where they
    // are written.
    if matches!(r.pick, PickKind::Pending) && (!r.in_order || r.reuse) {
        proof! { broadcast use lemma_asks_open; }
        if let Some(id) = any_id(pick) {
            return Err(Ended::Lacks(Lacks::Fit(id.clone())));
        }
        if !r.in_order {
            if let Some(id) = any_id(in_order) {
                return Err(Ended::Lacks(Lacks::Fit(id.clone())));
            }
        }
        if r.reuse {
            if let Some(id) = any_id(reuse) {
                return Err(Ended::Lacks(Lacks::Fit(id.clone())));
            }
        }
    }
    proof! {
        assert forall|f: World| #[trigger] suits(*w, f) implies takes(f, *p, r) by {}
        lemma_is_told(*w, *p, r);
    }
    Ok(r)
}

/// The id of an option that is open with no candidate known.
#[verus_spec(r =>
    ensures
        r matches Some(id) ==> (c matches Choice::Open(open) && open.candidates is None
            && *id == open.id),
)]
fn any_id<T>(c: &Choice<T>) -> Option<&String> {
    match c {
        Choice::Open(open) if open.candidates.is_none() => Some(&open.id),
        _ => None,
    }
}

/// "One of the steps after each stands as often as its `times` says."
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        p matches Plan::Sequence { steps: own, .. } && *own == *steps,
        times@.len() == steps@.len(),
    ensures
        match r {
            Ok(r) => (forall|q: SequenceOf| #[trigger] has_times(q, *p, times@) ==> formal::slots(
                q, steps@.len()) == slots_of(r@)) && forall|i: int| 0 <= i < r@.len() ==> (
                #[trigger] r@[i]).step < steps@.len(),
            Err(why) => why == Ended::Lacks(Lacks::Budget),
        },
)]
pub(crate) fn slots(
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only the contract reads it")
    )]
    p: &Plan,
    steps: &Vec<Step>,
    times: &Vec<u64>,
    budget: &Budget,
) -> Result<Vec<Slotted>, Ended> {
    let mut out: Vec<Slotted> = Vec::new();
    let mut i: usize = 0;
    proof! { assert(slots_of(out@) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= steps@.len(),
            p matches Plan::Sequence { steps: own, .. } && *own == *steps,
            times@.len() == steps@.len(),
            forall|q: SequenceOf| #[trigger] has_times(q, *p, times@) ==> formal::slots(q, i as nat)
                == slots_of(out@),
            forall|k: int| 0 <= k < out@.len() ==> (#[trigger] out@[k]).step < steps@.len(),
        decreases steps@.len() - i,
    ))]
    while i < steps.len() {
        let forbid = steps[i].forbid;
        let many = if forbid { 1 } else { times[i] };
        budget.spend(many)?;
        let mut k: u64 = 0;
        proof_decl! { let ghost was = slots_of(out@); }
        proof! {
            assert(was + Seq::new(0, |k: int| Slot { step: i as int, forbid }) =~= was);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= many,
                i < steps@.len(),
                slots_of(out@) == was + Seq::new(k as nat, |k: int| Slot { step: i as int, forbid }),
                forall|k: int| 0 <= k < out@.len() ==> (#[trigger] out@[k]).step < steps@.len(),
            decreases many - k,
        ))]
        while k < many {
            proof_decl! {
                let ghost before = slots_of(out@);
                let ghost one = Slot { step: i as int, forbid };
            }
            out.push(Slotted { step: i, forbid });
            proof! {
                let alike = |k: int| Slot { step: i as int, forbid };
                assert(slots_of(out@) =~= before.push(one));
                assert(Seq::new((k + 1) as nat, alike) =~= Seq::new(k as nat, alike).push(one));
                assert(slots_of(out@) =~= was + Seq::new((k + 1) as nat, alike));
            }
            k += 1;
        }
        proof! {
            assert forall|q: SequenceOf| #[trigger] has_times(q, *p, times@) implies formal::slots(
                q,
                (i + 1) as nat,
            ) == slots_of(out@) by {
                assert(q.steps[i as int].forbid == forbid);
                assert(formal::slots(q, (i + 1) as nat) =~= slots_of(out@));
            }
        }
        i += 1;
    }
    Ok(out)
}

verus! {

/// The numbers of the slots that are not forbidden.
pub open(crate) spec fn not_forbidden(slots: Seq<Slot>) -> Seq<int> {
    Seq::new(slots.len(), |i: int| i).filter(|i: int| !slots[i].forbid)
}

} // verus!

/// The slots that are not forbidden.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        ints_of(r@) == not_forbidden(slots_of(slots@)),
        forall|i: int| 0 <= i < r@.len() ==> #[trigger] r@[i] < slots@.len(),
)]
pub(crate) fn wanted(slots: &Vec<Slotted>) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    proof_decl! {
        let ghost all = slots_of(slots@);
        let ghost own = |i: int| !all[i].forbid;
    }
    proof! {
        reveal(Seq::filter);
        assert(ints_of(out@) =~= Seq::new(0, |i: int| i).filter(own));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= slots@.len(),
            all == slots_of(slots@),
            own == (|i: int| !all[i].forbid),
            ints_of(out@) == Seq::new(i as nat, |i: int| i).filter(own),
            forall|k: int| 0 <= k < out@.len() ==> #[trigger] out@[k] < slots@.len(),
        decreases slots@.len() - i,
    ))]
    while i < slots.len() {
        proof_decl! {
            let ghost was = ints_of(out@);
            let ghost next = Seq::new((i + 1) as nat, |i: int| i);
        }
        proof! {
            reveal(Seq::filter);
            assert(next.drop_last() =~= Seq::new(i as nat, |i: int| i));
            assert(next.last() == i);
            assert(all[i as int].forbid == slots@[i as int].forbid);
        }
        if !slots[i].forbid {
            out.push(i);
            proof! { assert(ints_of(out@) =~= was.push(i as int)); }
        }
        i += 1;
    }
    proof! {
        lemma_filtered_same(Seq::new(all.len(), |i: int| i), own, |i: int| !all[i].forbid);
    }
    out
}
