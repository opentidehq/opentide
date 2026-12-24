//! **Provenance**: "the events behind a row" (specs/mir.md, "Three
//! readings"), as what a module says of it before any run: the sources whose
//! events may stand behind the rows of a plan.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::backed::{backed_if, lemma_wider};
#[cfg(verus_keep_ghost)]
use crate::brought::{self, events_of, names_of};
use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::meaning::{World, table};
use crate::module::*;
#[cfg(verus_keep_ghost)]
use crate::part::*;
use crate::part::{At, Part, Way};
#[cfg(verus_keep_ghost)]
use crate::spent::there;
use crate::value::*;
use crate::words::*;

verus! {

/// Whether the rows of a part's own part, a plan's input or a step, are what
/// its rows come from, with the events behind them: "a `semi` or `anti` row
/// only its left row's", and a sequence's row "those of the rows it combines",
/// so none of a forbidden step or of `until`.
pub open spec fn brings(of: Part, i: int) -> bool {
    &&& 0 <= i < parts(of).len()
    &&& parts(of)[i].0 is Plan || parts(of)[i].0 is Step
    &&& match of {
        Part::Plan(Plan::Join { kind, .. }) => i == 0 || !(kind is Semi || kind is Anti),
        Part::Plan(Plan::Sequence { steps, .. }) => i < steps.len() && !steps[i].forbid,
        Part::Plan(_) | Part::Step(_) => true,
        _ => false,
    }
}

/// Whether each part on a way brings its events to the one that holds it.
pub open spec fn comes_along(of: Part, way: Way) -> bool
    decreases way.len(),
{
    way.len() > 0 ==> {
        &&& brings(of, way[0] as int)
        &&& comes_along(parts(of)[way[0] as int].0, way.skip(1))
    }
}

/// Whether some places are one way from a plan down to a source of its events,
/// through a `ref` at the end of each but the last.
pub open spec fn draws_on(m: Module, place: At, legs: Seq<At>, source: At) -> bool {
    &&& at(m, place) is Some
    &&& legs.len() > 0
    &&& legs[0].plan == place.plan
    &&& legs[0].way.len() >= place.way.len()
    &&& legs[0].way.take(place.way.len() as int) == place.way
    &&& comes_along(at(m, place)->0, legs[0].way.skip(place.way.len() as int))
    &&& forall|i: int|
        0 < i < legs.len() ==> comes_along(
            Part::Plan(m.plans[legs[i].plan]),
            (#[trigger] legs[i]).way,
        )
    &&& forall|i: int|
        0 <= i < legs.len() - 1 ==> at(m, #[trigger] legs[i]) == Some(
            Part::Plan(Plan::Ref { plan: legs[i + 1].plan }),
        )
    &&& legs.last() == source
    &&& at(m, source) matches Some(Part::Plan(p)) && names_of(p) is Some
}

/// The `source` and `alerts` nodes whose events may stand behind the rows of a
/// plan.
pub open spec fn provenance(m: Module, place: At) -> ISet<At> {
    ISet::new(|source: At| exists|legs: Seq<At>| draws_on(m, place, legs, source))
}

/// Whether an event of a run is of the source at a place.
pub open spec fn is_of(m: Module, source: At, run: Run, id: Text) -> bool {
    match at(m, source) {
        Some(Part::Plan(p)) => match names_of(p) {
            Some(names) => events_of(run, names).contains(id),
            None => false,
        },
        _ => false,
    }
}

/// The events of a run that are of one of them.
pub open spec fn may_stand_behind(m: Module, place: At, run: Run) -> ISet<Text> {
    ISet::new(
        |id: Text|
            exists|source: At| #[trigger]
                provenance(m, place).contains(source) && is_of(m, source, run, id),
    )
}

/// The part one further down a way.
pub proof fn lemma_part_at(of: Part, way: Way, i: nat)
    ensures
        part_at(of, way) is Some && i < parts(part_at(of, way)->0).len() ==> part_at(
            of,
            way.push(i),
        ) == Some(parts(part_at(of, way)->0)[i as int].0),
    decreases way.len(),
{
    let longer = way.push(i);
    if way.len() == 0 {
        assert(longer.skip(1) =~= Seq::empty());
        assert(part_at(parts(of)[i as int].0, longer.skip(1)) == Some(parts(of)[i as int].0));
    } else {
        assert(longer.skip(1) =~= way.skip(1).push(i));
        if way[0] < parts(of).len() {
            lemma_part_at(parts(of)[way[0] as int].0, way.skip(1), i);
        }
    }
}

/// A source of a part that brings its rows is one of the part that holds it.
proof fn lemma_longer(m: Module, place: At, i: nat, legs: Seq<At>, source: At)
    requires
        at(m, place) is Some,
        brings(at(m, place)->0, i as int),
        at(m, down(place, i)) == Some(parts(at(m, place)->0)[i as int].0),
        draws_on(m, down(place, i), legs, source),
    ensures
        draws_on(m, place, legs, source),
{
    hide(part_at);
    hide(parts);
    hide(brings);
    let n = place.way.len() as int;
    let first = legs[0].way;
    let longer = place.way.push(i);
    assert(first.take(n) =~= longer.take(n)) by {
        assert forall|k: int| 0 <= k < n implies first[k] == longer[k] by {
            assert(first[k] == first.take(n + 1)[k]);
        }
    }
    assert(longer.take(n) =~= place.way);
    assert(first[n] == first.take(n + 1)[n]);
    assert(first.skip(n)[0] == i);
    assert(first.skip(n).skip(1) =~= first.skip(n + 1));
}

/// The place of a part of the part at a place.
spec fn down(place: At, i: nat) -> At {
    At { plan: place.plan, way: place.way.push(i) }
}

/// What stands behind the rows of a part that brings them does behind those of
/// the part that holds it.
proof fn lemma_child(m: Module, run: Run, place: At, i: nat)
    requires
        at(m, place) matches Some(of) && brings(of, i as int),
    ensures
        at(m, down(place, i)) == Some(parts(at(m, place)->0)[i as int].0),
        may_stand_behind(m, down(place, i), run).subset_of(may_stand_behind(m, place, run)),
{
    hide(draws_on);
    hide(is_of);
    lemma_part_at(Part::Plan(m.plans[place.plan]), place.way, i);
    let child = down(place, i);
    assert forall|source: At| #[trigger] provenance(m, child).contains(source) implies provenance(
        m,
        place,
    ).contains(source) by {
        let legs = choose|legs: Seq<At>| draws_on(m, child, legs, source);
        lemma_longer(m, place, i, legs, source);
    }
}

/// The same through a `ref`.
proof fn lemma_named(m: Module, run: Run, place: At, plan: Text)
    requires
        at(m, place) == Some(Part::Plan(Plan::Ref { plan })),
        m.plans.contains_key(plan),
    ensures
        may_stand_behind(m, At { plan, way: Seq::empty() }, run).subset_of(
            may_stand_behind(m, place, run),
        ),
{
    let top = At { plan, way: Seq::empty() };
    assert forall|source: At| #[trigger] provenance(m, top).contains(source) implies provenance(
        m,
        place,
    ).contains(source) by {
        let legs = choose|legs: Seq<At>| draws_on(m, top, legs, source);
        let all = seq![place] + legs;
        assert(legs[0].way.skip(0) =~= legs[0].way);
        assert(place.way.take(place.way.len() as int) =~= place.way);
        assert(place.way.skip(place.way.len() as int).len() == 0);
        assert forall|i: int| 0 < i < all.len() implies comes_along(
            Part::Plan(m.plans[all[i].plan]),
            (#[trigger] all[i]).way,
        ) by {
            assert(all[i] == legs[i - 1]);
        }
        assert forall|i: int| 0 <= i < all.len() - 1 implies at(m, #[trigger] all[i]) == Some(
            Part::Plan(Plan::Ref { plan: all[i + 1].plan }),
        ) by {
            assert(all[i + 1] == legs[i]);
            if i > 0 {
                assert(all[i] == legs[i - 1]);
            }
        }
        assert(all.last() == legs.last());
        assert(draws_on(m, place, all, source));
    }
}

/// A source is its own.
proof fn lemma_own(m: Module, run: Run, place: At, p: Plan)
    requires
        at(m, place) == Some(Part::Plan(p)),
        names_of(p) is Some,
    ensures
        events_of(run, names_of(p)->0).subset_of(may_stand_behind(m, place, run)),
{
    assert(place.way.take(place.way.len() as int) =~= place.way);
    assert(place.way.skip(place.way.len() as int).len() == 0);
    assert(draws_on(m, place, seq![place], place));
    assert(provenance(m, place).contains(place));
}

/// The rows of an input, by what may stand behind those of its node.
proof fn lemma_from(m: Module, run: Run, place: At, i: nat, rows: Fate<Table>)
    requires
        at(m, place) matches Some(of) && brings(of, i as int),
        backed_if(rows, may_stand_behind(m, At { plan: place.plan, way: place.way.push(i) }, run)),
    ensures
        backed_if(rows, may_stand_behind(m, place, run)),
{
    lemma_child(m, run, place, i);
    if let Ok(rows) = rows {
        lemma_wider(
            rows,
            may_stand_behind(m, At { plan: place.plan, way: place.way.push(i) }, run),
            may_stand_behind(m, place, run),
        );
    }
}

/// Of an input that is the first part of its node.
proof fn lemma_input(
    m: Module,
    e: Env,
    run: Run,
    left: nat,
    place: At,
    p: Plan,
    input: Plan,
    at: Scope,
)
    requires
        crate::part::at(m, place) == Some(Part::Plan(p)),
        plan_parts(p).len() > 0,
        plan_parts(p)[0].0 == Part::Plan(input),
        brings(Part::Plan(p), 0),
        decreases_to!(p => input),
    ensures
        backed_if(
            table(World { module: m, env: e, run, left }, input, at),
            may_stand_behind(m, place, run),
        ),
    decreases left, input, 1nat,
{
    hide(table);
    hide(may_stand_behind);
    lemma_child(m, run, place, 0);
    lemma_all(m, e, run, left, down(place, 0), input, at);
    lemma_from(m, run, place, 0, table(World { module: m, env: e, run, left }, input, at));
}

/// **M5**, for any plan at a place, evaluated anywhere.
#[verifier::spinoff_prover]
proof fn lemma_all(m: Module, e: Env, run: Run, left: nat, place: At, p: Plan, at: Scope)
    requires
        crate::part::at(m, place) == Some(Part::Plan(p)),
    ensures
        backed_if(
            table(World { module: m, env: e, run, left }, p, at),
            may_stand_behind(m, place, run),
        ),
    decreases left, p, 0nat,
{
    hide(table);
    hide(may_stand_behind);
    hide(provenance);
    let w = World { module: m, env: e, run, left };
    let ids = may_stand_behind(m, place, run);
    match p {
        Plan::Source { .. } | Plan::Alerts { .. } => {
            lemma_own(m, run, place, p);
            brought::lemma_source(w, p, at, ids);
        },
        Plan::Values { .. } | Plan::Reference { .. } => brought::lemma_unbacked(w, p, at, ids),
        Plan::Ref { plan } => {
            if left > 0 && m.plans.contains_key(plan) {
                let top = At { plan, way: Seq::empty() };
                lemma_named(m, run, place, plan);
                assert forall|at: Scope| #[trigger] there(at) implies backed_if(
                    table(w.deeper(), m.plans[plan], at),
                    ids,
                ) by {
                    lemma_all(m, e, run, (left - 1) as nat, top, m.plans[plan], at);
                    if let Ok(rows) = table(w.deeper(), m.plans[plan], at) {
                        lemma_wider(rows, may_stand_behind(m, top, run), ids);
                    }
                }
            }
            brought::lemma_ref(w, plan, at, ids);
        },
        Plan::Filter { input, .. } => {
            lemma_input(m, e, run, left, place, p, *input, at.part(0));
            brought::lemma_filter(w, p, at, ids);
        },
        Plan::Map { input, .. } => {
            lemma_input(m, e, run, left, place, p, *input, at.part(0));
            brought::lemma_map(w, p, at, ids);
        },
        Plan::Expand { input, .. } => {
            lemma_input(m, e, run, left, place, p, *input, at.part(0));
            brought::lemma_expand(w, p, at, ids);
        },
        Plan::Hop { input, .. } => {
            lemma_input(m, e, run, left, place, p, *input, at.part(0));
            brought::lemma_hop(w, p, at, ids);
        },
        Plan::Group { input, .. } => {
            lemma_input(m, e, run, left, place, p, *input, at.part(0));
            brought::lemma_group(w, p, at, ids);
        },
        Plan::Window { input, .. } => {
            lemma_input(m, e, run, left, place, p, *input, at.part(0));
            brought::lemma_window(w, p, at, ids);
        },
        Plan::Session { input, .. } => {
            lemma_input(m, e, run, left, place, p, *input, at.part(0));
            brought::lemma_session(w, p, at, ids);
        },
        Plan::Scan { input, .. } => {
            lemma_input(m, e, run, left, place, p, *input, at.part(0));
            brought::lemma_scan(w, p, at, ids);
        },
        Plan::Fill { input, .. } => {
            lemma_input(m, e, run, left, place, p, *input, at.part(0));
            brought::lemma_fill(w, p, at, ids);
        },
        Plan::Keep { input, .. } => {
            lemma_input(m, e, run, left, place, p, *input, at.part(0));
            brought::lemma_keep(w, p, at, ids);
        },
        Plan::Write { input, .. } => {
            lemma_input(m, e, run, left, place, p, *input, at);
            brought::lemma_write(w, p, at, ids);
        },
        Plan::Path { link, .. } => {
            lemma_input(m, e, run, left, place, p, *link, at.part(0));
            brought::lemma_path(w, p, at, ids);
        },
        Plan::Union { inputs, .. } => {
            assert forall|i: int| 0 <= i < inputs.len() implies backed_if(
                table(w, #[trigger] inputs[i], at.part(i as nat)),
                ids,
            ) by {
                assert(plan_parts(p)[i].0 == Part::Plan(inputs[i]));
                lemma_child(m, run, place, i as nat);
                lemma_all(m, e, run, left, down(place, i as nat), inputs[i], at.part(i as nat));
                lemma_from(m, run, place, i as nat, table(w, inputs[i], at.part(i as nat)));
            }
            brought::lemma_union(w, p, at, ids);
        },
        Plan::Opaque { inputs, .. } => {
            assert forall|i: int| 0 <= i < inputs.len() implies backed_if(
                table(w, #[trigger] inputs[i], at.part(i as nat)),
                ids,
            ) by {
                assert(plan_parts(p)[i].0 == Part::Plan(inputs[i]));
                lemma_child(m, run, place, i as nat);
                lemma_all(m, e, run, left, down(place, i as nat), inputs[i], at.part(i as nat));
                lemma_from(m, run, place, i as nat, table(w, inputs[i], at.part(i as nat)));
            }
            brought::lemma_box(w, p, at, ids);
        },
        Plan::Join { kind, left: a, right: b, .. } => {
            lemma_input(m, e, run, left, place, p, *a, at.part(0));
            if !(kind is Semi || kind is Anti) {
                assert(plan_parts(p)[1].0 == Part::Plan(*b));
                lemma_child(m, run, place, 1);
                lemma_all(m, e, run, left, down(place, 1), *b, at.part(1));
                lemma_from(m, run, place, 1, table(w, *b, at.part(1)));
            }
            brought::lemma_join(w, p, at, ids);
        },
        Plan::Apply { input, plan, .. } => {
            lemma_input(m, e, run, left, place, p, *input, at.part(0));
            assert(plan_parts(p)[1].0 == Part::Plan(*plan));
            assert forall|at: Scope| #[trigger] there(at) implies backed_if(
                table(w, *plan, at),
                ids,
            ) by {
                lemma_child(m, run, place, 1);
                lemma_all(m, e, run, left, down(place, 1), *plan, at);
                lemma_from(m, run, place, 1, table(w, *plan, at));
            }
            brought::lemma_apply(w, p, at, ids);
        },
        Plan::Sequence { steps, .. } => {
            assert forall|k: int|
                0 <= k < steps.len() && !(#[trigger] steps[k]).forbid implies backed_if(
                table(w, *steps[k].input, at.part(0).part(k as nat)),
                ids,
            ) by {
                let here = at.part(0).part(k as nat);
                let input = *steps[k].input;
                assert(plan_parts(p)[k].0 == Part::Step(steps[k]));
                lemma_child(m, run, place, k as nat);
                let of_step = down(place, k as nat);
                assert(parts(Part::Step(steps[k]))[0].0 == Part::Plan(input));
                lemma_child(m, run, of_step, 0);
                lemma_all(m, e, run, left, down(of_step, 0), input, here);
                lemma_from(m, run, of_step, 0, table(w, input, here));
                lemma_from(m, run, place, k as nat, table(w, input, here));
            }
            brought::lemma_sequence(w, p, at, ids);
        },
    }
}

/// **M5**: "the events it allows behind a node's rows contain those that
/// `rows` puts there".
pub proof fn provenance_is_right(
    m: Module,
    e: Env,
    run: Run,
    left: nat,
    place: At,
    p: Plan,
    scope: Scope,
    i: int,
    id: Text,
)
    requires
        at(m, place) == Some(Part::Plan(p)),
        table(World { module: m, env: e, run, left }, p, scope) matches Ok(rows) && 0 <= i
            < rows.len() && rows[i].behind.contains(id),
    ensures
        may_stand_behind(m, place, run).contains(id),
{
    hide(table);
    hide(may_stand_behind);
    lemma_all(m, e, run, left, place, p, scope);
    let rows = table(World { module: m, env: e, run, left }, p, scope)->Ok_0;
    crate::backed::lemma_row(rows, may_stand_behind(m, place, run), i);
    reveal(crate::backed::within);
}

} // verus!
