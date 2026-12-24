//! The steps of a walk through a module's plans: what each adds to what is
//! read, and to what is asked of the plans that are left.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::alert::{is_named, is_read};
#[cfg(verus_keep_ghost)]
use opentide_semantics::brought;
#[cfg(verus_keep_ghost)]
use opentide_semantics::demand::Columns;
#[cfg(verus_keep_ghost)]
use opentide_semantics::followed::*;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{apart, each_once, no_plan_refers_to_itself};
#[cfg(verus_keep_ghost)]
use opentide_semantics::lineage as formal_need;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::named as is_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{self as formal, Way, part_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::sources::{asks_for, has_column};

use crate::asked::Asked;
#[cfg(verus_keep_ghost)]
use crate::asked::asked_of;
use crate::demand::need;
#[cfg(verus_keep_ghost)]
use crate::gathered::{lemma_at, lemma_number, plan_roots};
use crate::going::*;
#[cfg(verus_keep_ghost)]
use crate::heights::ref_to;
use crate::heights::{number_of, plan_named};
use crate::module::*;
use crate::part::{Own, Part, parts};
#[cfg(verus_keep_ghost)]
use crate::part::{owns, part_of};
#[cfg(verus_keep_ghost)]
use crate::rules::first_names;
#[cfg(verus_keep_ghost)]
use crate::tall::{lemma_tall, tall};
#[cfg(verus_keep_ghost)]
use crate::view::*;

verus! {

/// Whether it does by naming the source itself.
#[verifier::opaque_outside_module]
pub open spec fn names_it(
    of: formal::Part,
    columns: Columns,
    source: Seq<char>,
    column: Option<Seq<char>>,
) -> bool {
    is_named(of, source) && has_column(columns, column)
}

/// Whether a part names no plan.
#[verifier::opaque_outside_module]
pub open spec fn no_ref(of: formal::Part) -> bool {
    forall|name: Seq<char>| of != #[trigger] ref_to(name)
}

/// The parts a part holds itself.
#[verifier::opaque_outside_module]
pub open spec fn own_parts(of: formal::Part) -> formal::Parts {
    formal::parts(of)
}

/// Whether one of its own parts before one does.
#[verifier::opaque_outside_module]
pub open spec fn asked_before(
    m: means::Module,
    of: formal::Part,
    columns: Columns,
    n: int,
    source: Seq<char>,
    column: Option<Seq<char>>,
) -> bool {
    exists|i: int|
        0 <= i < n && asks_it(
            m,
            (#[trigger] formal::parts(of)[i]).0,
            formal_need::need(of, i, columns),
            source,
            column,
        )
}

/// What is read so far, or will be.
#[verifier::opaque_outside_module]
pub open spec fn in_all(
    m: means::Module,
    roots: Seq<formal::Part>,
    of: Going,
    source: Seq<char>,
    column: Option<Seq<char>>,
) -> bool {
    gives(of.out@, source, column) || waits(m, roots, of.waiting@, source, column)
}

/// What a well-formed module holds of a part: a `join`'s names stay apart, a
/// `ref`'s plan is there, and the module reads the sources it names.
#[verifier::opaque_outside_module]
pub open spec fn is_good(m: means::Module, of: formal::Part) -> bool {
    &&& of matches formal::Part::Plan(means::Plan::Join { names, .. }) ==> apart(names)
    &&& of matches formal::Part::Plan(means::Plan::Ref { plan }) ==> m.plans.contains_key(plan)
    &&& forall|source: Seq<char>| #[trigger] is_named(of, source) ==> is_read(m, source)
}

/// And of every part in it.
#[verifier::opaque_outside_module]
pub open spec fn all_good(m: means::Module, of: formal::Part) -> bool {
    forall|way: Way| #[trigger] part_at(of, way) is Some ==> is_good(m, part_at(of, way)->0)
}

/// Whether a part names a plan somewhere.
#[verifier::opaque_outside_module]
pub open spec fn names_plan(of: formal::Part, plan: Seq<char>) -> bool {
    exists|way: Way| #[trigger] part_at(of, way) == Some(ref_to(plan))
}

/// Whether some plans are those of a module, and all is well with them.
#[verifier::opaque_outside_module]
pub open spec fn are_its(m: means::Module, plans: Vec<(String, Plan)>) -> bool {
    &&& m.plans == named(named_plans_of(plans))
    &&& each_once(first_names(named_plans_of(plans)))
    &&& no_plan_refers_to_itself(m)
    &&& forall|i: int| 0 <= i < plans@.len() ==> all_good(m, #[trigger] plan_roots(plans)[i])
}

/// All that is so of a part and every part in it is so of each of its own.
proof fn lemma_good_parts(m: means::Module, of: formal::Part)
    requires
        all_good(m, of),
    ensures
        is_good(m, of),
        forall|i: int|
            0 <= i < formal::parts(of).len() ==> all_good(m, (#[trigger] formal::parts(of)[i]).0),
        forall|i: int, plan: Seq<char>|
            0 <= i < formal::parts(of).len() && #[trigger] names_plan(
                (#[trigger] formal::parts(of)[i]).0,
                plan,
            ) ==> names_plan(of, plan),
{
    hide(is_good);
    hide(formal::parts);
    let none: Way = Seq::empty();
    assert(part_at(of, none) == Some(of));
    assert forall|i: int, way: Way| 0 <= i < formal::parts(of).len() implies #[trigger] part_at(
        (#[trigger] formal::parts(of)[i]).0,
        way,
    ) == part_at(of, seq![i as nat] + way) by {
        assert((seq![i as nat] + way).skip(1) =~= way);
    }
}

/// Whether a walk has gone on from one point to another by a part: no plan
/// waits that did not, but where the part names it, and nothing is read of a
/// source that the module does not read.
#[verifier::opaque_outside_module]
pub open spec fn gone_on(
    m: means::Module,
    plans: Vec<(String, Plan)>,
    of: formal::Part,
    was: Going,
    now: Going,
) -> bool {
    &&& was.waiting@.len() == plans@.len() ==> now.waiting@.len() == plans@.len()
    &&& was.waiting@.len() == plans@.len() ==> forall|j: int|
        0 <= j < plans@.len() && (#[trigger] now.waiting@[j]) is Some ==> was.waiting@[j] is Some
            || names_plan(of, plans@[j].0@)
    &&& forall|source: Seq<char>| #[trigger]
        speaks(now.out@, source) ==> speaks(was.out@, source) || is_read(m, source)
    &&& forall|source: Seq<char>| #[trigger] speaks(was.out@, source) ==> speaks(now.out@, source)
}

/// It has by a part when it has by one of its own.
pub(crate) proof fn lemma_gone_on(
    m: means::Module,
    plans: Vec<(String, Plan)>,
    of: formal::Part,
    i: int,
    a: Going,
    b: Going,
    c: Going,
)
    requires
        gone_on(m, plans, of, a, b),
        0 <= i < own_parts(of).len(),
        gone_on(m, plans, own_parts(of)[i].0, b, c),
        all_good(m, of),
    ensures
        gone_on(m, plans, of, a, c),
{
    lemma_good_parts(m, of);
}

/// What a `ref` asks is what its plan does.
proof fn lemma_ref(m: means::Module, plans: Vec<(String, Plan)>, j: int, columns: Columns)
    requires
        are_its(m, plans),
        0 <= j < plans@.len(),
    ensures
        forall|source: Seq<char>, column: Option<Seq<char>>| #[trigger]
            asks_it(m, ref_to(plans@[j].0@), columns, source, column) == asks_it(
                m,
                plan_roots(plans)[j],
                columns,
                source,
                column,
            ),
{
    reveal(asks_it);
    let name = plans@[j].0@;
    lemma_at(m, plans, j, Seq::empty());
    assert forall|source: Seq<char>, column: Option<Seq<char>>| #[trigger]
        asks_it(m, ref_to(name), columns, source, column) == asks_it(
            m,
            plan_roots(plans)[j],
            columns,
            source,
            column,
        ) by {
        lemma_asks_ref(m, name, columns, source, column);
    }
}

/// What a part that is no `ref` asks is what it names, and what its own parts
/// ask.
pub(crate) proof fn lemma_by_parts(m: means::Module, of: formal::Part, columns: Columns)
    requires
        no_ref(of),
    ensures
        forall|source: Seq<char>, column: Option<Seq<char>>| #[trigger]
            asks_it(m, of, columns, source, column) == (names_it(of, columns, source, column)
                || asked_before(m, of, columns, own_parts(of).len() as int, source, column)),
{
    if let formal::Part::Plan(means::Plan::Ref { plan }) = of {
        assert(of == ref_to(plan));
    }
    reveal(asks_it);
    assert forall|source: Seq<char>, column: Option<Seq<char>>| #[trigger]
        asks_it(m, of, columns, source, column) == (names_it(of, columns, source, column)
            || asked_before(m, of, columns, formal::parts(of).len() as int, source, column)) by {
        lemma_asks_parts(m, of, columns, source, m.plans.dom().len(), column);
    }
}

/// None is before the first; and before the next are those, and this one.
pub(crate) proof fn lemma_before(m: means::Module, of: formal::Part, columns: Columns, n: int)
    requires
        0 <= n,
    ensures
        forall|source: Seq<char>, column: Option<Seq<char>>|
            !#[trigger] asked_before(m, of, columns, 0, source, column),
        forall|source: Seq<char>, column: Option<Seq<char>>| #[trigger]
            asked_before(m, of, columns, n + 1, source, column) == (asked_before(
                m,
                of,
                columns,
                n,
                source,
                column,
            ) || asks_it(m, own_parts(of)[n].0, formal_need::need(of, n, columns), source, column)),
{
}

/// What is so of a part of a well-formed module, and of its own.
pub(crate) proof fn lemma_good(m: means::Module, of: formal::Part)
    requires
        all_good(m, of),
    ensures
        forall|name: Seq<char>| of == #[trigger] ref_to(name) ==> m.plans.contains_key(name),
        forall|i: int|
            #![trigger own_parts(of)[i]]
            0 <= i < own_parts(of).len() ==> all_good(m, own_parts(of)[i].0) && tall(
                own_parts(of)[i].0,
            ) < tall(of),
{
    lemma_good_parts(m, of);
    lemma_tall(of);
}

} // verus!

verus! {

/// What a walk has when it has read what a part names.
proof fn lemma_read_here(
    m: means::Module,
    plans: Vec<(String, Plan)>,
    of: formal::Part,
    columns: Columns,
    was: Going,
    now: Going,
)
    requires
        all_good(m, of),
        now.waiting == was.waiting,
        match names_by(of) {
            Some(names) => {
                &&& forall|source: Seq<char>, column: Option<Seq<char>>| #[trigger]
                    gives(now.out@, source, column) == (gives(was.out@, source, column) || is_of(
                        names,
                        source,
                    ) && has_column(columns, column))
                &&& forall|source: Seq<char>| #[trigger]
                    speaks(now.out@, source) == (speaks(was.out@, source) || is_of(names, source))
            },
            None => now == was,
        },
    ensures
        gone_on(m, plans, of, was, now),
        forall|source: Seq<char>, column: Option<Seq<char>>| #[trigger]
            in_all(m, plan_roots(plans), now, source, column) == (in_all(
                m,
                plan_roots(plans),
                was,
                source,
                column,
            ) || names_it(of, columns, source, column)),
{
    hide(is_of);
    hide(is_read);
    lemma_good_parts(m, of);
    reveal(names_by);
    assert forall|source: Seq<char>| #[trigger]
        is_named(of, source) == (names_by(of) matches Some(names) && is_of(names, source)) by {}
    if let Some(names) = names_by(of) {
        assert forall|source: Seq<char>| is_of(names, source) implies is_read(m, source) by {
            assert(is_named(of, source));
        }
    }
}

} // verus!

/// Reads what a part names itself.
#[verus_spec(
    with Ghost(m): Ghost<means::Module>, Ghost(plans): Ghost<Vec<(String, Plan)>>
    requires
        all_good(m, part_of(of)),
    ensures
        final(to).waiting == old(to).waiting,
        gone_on(m, plans, part_of(of), *old(to), *final(to)),
        forall|source: Seq<char>, column: Option<Seq<char>>|
            #[trigger] in_all(m, plan_roots(plans), *final(to), source, column)
            == (in_all(m, plan_roots(plans), *old(to), source, column)
                || names_it(part_of(of), asked_of(*columns), source, column)),
)]
pub(crate) fn read_here(of: Part<'_>, columns: &Asked, to: &mut Going) {
    if let Some(names) = sources_named(of) {
        give(&mut to.out, names, columns);
    }
    proof! { lemma_read_here(m, plans, part_of(of), asked_of(*columns), *old(to), *to); }
}

/// Has what is asked of a `ref` wait at the plan it names.
#[verus_spec(
    with Ghost(m): Ghost<means::Module>
    requires
        are_its(m, *plans),
        m.plans.contains_key(name@),
        old(to).waiting@.len() == plans@.len(),
    ensures
        final(to).waiting@.len() == plans@.len(),
        gone_on(m, *plans, ref_to(name@), *old(to), *final(to)),
        forall|source: Seq<char>, column: Option<Seq<char>>|
            #[trigger] in_all(m, plan_roots(*plans), *final(to), source, column)
            == (in_all(m, plan_roots(*plans), *old(to), source, column)
                || asks_it(m, ref_to(name@), asked_of(*columns), source, column)),
)]
pub(crate) fn wait_there(plans: &Vec<(String, Plan)>, name: &str, columns: &Asked, to: &mut Going) {
    proof! { let _ = lemma_number(m, *plans, name@); }
    if let Some(j) = number_of(plans, name) {
        proof! { lemma_ref(m, *plans, j as int, asked_of(*columns)); }
        proof_with! { Ghost(m), Ghost(plan_roots(*plans)) }
        wait(&mut to.waiting, j, columns);
        proof! {
            let none: Way = Seq::empty();
            assert(part_at(ref_to(name@), none) == Some(ref_to(name@)));
        }
    }
}

/// What a part asks of one of its own.
#[verus_spec(r =>
    with Ghost(m): Ghost<means::Module>
    requires
        all_good(m, part_of(of)),
    ensures
        asked_of(r) == formal_need::need(part_of(of), i as int, asked_of(*columns)),
)]
pub(crate) fn ask(of: Part<'_>, i: usize, columns: &Asked) -> Asked {
    proof! { lemma_good_parts(m, part_of(of)); }
    need(of, i, columns)
}

/// The parts a part holds itself.
#[verus_spec(r =>
    ensures
        owns(r@) == own_parts(part_of(of)),
)]
pub(crate) fn those_of(of: Part<'_>) -> Vec<Own<'_>> {
    parts(of)
}

/// The plan a part names, which the module has.
#[verus_spec(r =>
    with Ghost(m): Ghost<means::Module>
    requires
        all_good(m, part_of(of)),
    ensures
        match r {
            Some(name) => part_of(of) == ref_to(name@) && m.plans.contains_key(name@),
            None => no_ref(part_of(of)),
        },
)]
pub(crate) fn plan_here(of: Part<'_>) -> Option<&String> {
    proof! { lemma_good(m, part_of(of)); }
    plan_named(of)
}
