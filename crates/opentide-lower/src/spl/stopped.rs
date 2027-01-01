//! A run that Splunk fails is one that the module stops: what a stage makes of a plan that stops a
//! run stops it too.
//!
//! Splunk refuses a search for its window before any event is read, and the plan of its first
//! stage stops there ([`refused`]). The plan of a later stage reads the one before it, so the
//! stop goes through ([`carries`]), to the last plan of the module.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Crumb, Scope, Site, Stop, Table as Tuples};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table as gives_table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::boxed::boxed_name;

#[cfg(verus_keep_ghost)]
use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::begun::{refused, refuses};
#[cfg(verus_keep_ghost)]
use super::flows::{goes_on, lemma_goes_on_itself, lemma_more_named};
#[cfg(verus_keep_ghost)]
use super::held::{Runs, Whole};
#[cfg(verus_keep_ghost)]
use super::pins::{pins, put_from};
#[cfg(verus_keep_ghost)]
use super::plain::{Does, Search, Stage};
#[cfg(verus_keep_ghost)]
use super::table::{Column, Table};
#[cfg(verus_keep_ghost)]
use super::windowed::fails;
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{
    is_node, lemma_apply_says, lemma_expand_says, lemma_keep_says, lemma_window_says,
};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, lemma_dressed_plan, lemma_there, says_plan};
#[cfg(verus_keep_ghost)]
use crate::session::{is_named, refers};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground};

verus! {

// ---- What is said
/// Whether a module has the plans that a lowering has named so far.
closed spec fn has_named(w: World, me: Lowering) -> bool {
    let named = me.session.named();
    &&& admits(w.module, w.env)
    &&& w.left >= named.len()
    &&& forall|i: int|
        0 <= i < named.len() ==> {
            let one = #[trigger] named[i];
            w.module.plans.contains_key(one.0) && says_plan(one.1, w.module.plans[one.0])
        }
}

/// Whether the plan of a table stops these runs, in every module that has the plans that the
/// lowering has named.
#[verifier::opaque]
pub(in crate::spl) closed spec fn stops(me: Lowering, table: Table, these: Runs) -> bool {
    forall|w: World, p: means::Plan|
        has_named(w, me) && these(ground(w)) && #[trigger] says_plan(table.plan.formal(), p)
            ==> #[trigger] fails(w, p)
}

/// Whether a table stops each run that the one before it stops.
pub(in crate::spl) open spec fn carries(
    was: Lowering,
    from: Table,
    me: Lowering,
    to: Table,
) -> bool {
    forall|these: Runs| #[trigger] stops(was, from, these) ==> stops(me, to, these)
}

/// Whether no list function is being looked into.
pub(in crate::spl) open spec fn has_no_element(me: Lowering) -> bool {
    me.elements() == Map::<Text, Text>::empty()
}

/// The runs whose window Splunk refuses.
pub(in crate::spl) open spec fn refusals(whole: Whole, of: Search) -> Runs {
    |g: Ground| refuses(g, whole, of)
}

/// Whether a later stage of this kind is one whose plan stops where the one before it does.
/// Each that `told_stage` names is one but `inputlookup`, which only begins a search.
pub(in crate::spl) open spec fn stops_on(of: Stage) -> bool {
    match of.does {
        Does::Search(_) | Does::Where(_) | Does::Regex(_) => true,
        Does::Eval(_) | Does::Columns(_) | Does::Rename(_) | Does::Fill(_) | Does::Rex(_) => true,
        Does::Makemv(_) | Does::Nomv(_) | Does::Convert(_) | Does::Bin(_) => true,
        Does::Counts(_) | Does::Top(_) | Does::Lookup(_) | Does::Mvexpand(_) => true,
        Does::Unread => !boxed_name(of.name@),
        Does::Head(_) | Does::Dedup(_) | Does::Sort(_) => true,
        _ => false,
    }
}

/// The one plan that a plan reads first, where a stop of it is its own.
pub(in crate::spl) open spec fn input_of(p: means::Plan) -> Option<means::Plan> {
    match p {
        means::Plan::Filter { input, .. } => Some(*input),
        means::Plan::Map { input, .. } => Some(*input),
        means::Plan::Expand { input, .. } => Some(*input),
        means::Plan::Group { input, .. } => Some(*input),
        means::Plan::Window { input, .. } => Some(*input),
        means::Plan::Keep { input, .. } => Some(*input),
        means::Plan::Apply { input, .. } => Some(*input),
        _ => None,
    }
}

/// Whether a plan of a draft stops wherever another does.
pub(in crate::spl) open spec fn rests(j: formal::Json, of: formal::Json) -> bool {
    forall|w: World, p: means::Plan| #[trigger]
        says_plan(j, p) && (forall|q: means::Plan| #[trigger] says_plan(of, q) ==> fails(w, q))
            ==> #[trigger] fails(w, p)
}

/// Whether what a plan of a draft says reads another first.
pub(in crate::spl) open spec fn is_over(j: formal::Json, of: formal::Json) -> bool {
    forall|p: means::Plan| #[trigger]
        says_plan(j, p) ==> (input_of(p) matches Some(input) && says_plan(of, input))
}

// ---- One plan
/// A plan stops where the one that it reads does.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_over_fails(w: World, p: means::Plan)
    requires
        input_of(p) matches Some(input) && fails(w, input),
    ensures
        fails(w, p),
{
    let input = input_of(p)->Some_0;
    assert forall|at: Scope| #[trigger] gives_table(w, p, at) == Err::<Tuples, Stop>(Stop::Run) by {
        reveal(gives_table);
        assert(gives_table(w, input, at.part(0)) == Err::<Tuples, Stop>(Stop::Run));
    }
}

/// A plan that reads another first stops wherever that does.
pub(in crate::spl) proof fn lemma_rests_over(j: formal::Json, of: formal::Json)
    requires
        is_over(j, of),
    ensures
        rests(j, of),
{
    assert forall|w: World, p: means::Plan| #[trigger]
        says_plan(j, p) && (forall|q: means::Plan| #[trigger]
            says_plan(of, q) ==> fails(w, q)) implies #[trigger] fails(w, p) by {
        lemma_over_fails(w, p);
    }
}

/// It does through the plans between them.
pub(in crate::spl) proof fn lemma_rests_through(
    j: formal::Json,
    mid: formal::Json,
    of: formal::Json,
)
    requires
        rests(j, mid),
        rests(mid, of),
    ensures
        rests(j, of),
{
    assert forall|w: World, p: means::Plan| #[trigger]
        says_plan(j, p) && (forall|q: means::Plan| #[trigger]
            says_plan(of, q) ==> fails(w, q)) implies #[trigger] fails(w, p) by {
        assert forall|q: means::Plan| #[trigger] says_plan(mid, q) implies fails(w, q) by {}
    }
}

/// A node of these kinds reads what is under `input` first.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_node_rests(
    j: formal::Json,
    kind: Text,
    of: formal::Json,
    fields: Seq<(Text, formal::Json)>,
)
    requires
        kind == "keep"@ || kind == "expand"@ || kind == "apply"@ || kind == "window"@,
        is_node(j, kind, fields),
        fields.len() > 0,
        fields[0] == ("input"@, of),
        forall|i: int|
            0 < i < fields.len() ==> (#[trigger] fields[i]).0 != "input"@ && fields[i].0 != "node"@,
    ensures
        rests(j, of),
{
    assert("input"@ != "node"@) by {
        reveal_strlit("node");
        reveal_strlit("input");
    }
    let all = seq![("node"@, formal::Json::Str(kind))] + fields;
    assert(all[1] == fields[0]);
    assert forall|n: int| 1 < n < all.len() implies (#[trigger] all[n]).0 != "input"@ && all[n].0
        != "node"@ by {
        assert(all[n] == fields[n - 1]);
    }
    lemma_there(all, 0);
    lemma_there(all, 1);
    assert forall|p: means::Plan| #[trigger] says_plan(j, p) implies (input_of(p) matches Some(
        input,
    ) && says_plan(of, input)) by {
        if kind == "keep"@ {
            lemma_keep_says(j, p);
        } else if kind == "expand"@ {
            lemma_expand_says(j, p);
        } else if kind == "apply"@ {
            lemma_apply_says(j, p);
        } else {
            lemma_window_says(j, p);
        }
    }
    lemma_rests_over(j, of);
}

// ---- The first stage
/// The first stage stops the runs that Splunk refuses.
pub(in crate::spl) proof fn lemma_first_stops(me: Lowering, whole: Whole, to: Table, of: Search)
    requires
        refused(whole, to, of),
    ensures
        stops(me, to, refusals(whole, of)),
{
    reveal(stops);
}

// ---- The next
/// A table carries itself, for a lowering that goes on.
pub(in crate::spl) proof fn lemma_carries_on(was: Lowering, me: Lowering, table: Table)
    requires
        goes_on(me, was),
    ensures
        carries(was, table, me, table),
{
    reveal(stops);
    lemma_more_named(me, was);
    assert forall|w: World| has_named(w, me) implies #[trigger] has_named(w, was) by {
        let (few, all) = (was.session.named(), me.session.named());
        assert forall|i: int| 0 <= i < few.len() implies {
            let one = #[trigger] few[i];
            w.module.plans.contains_key(one.0) && says_plan(one.1, w.module.plans[one.0])
        } by {
            assert(few[i] == all[i]);
        }
    }
}

/// A table whose plan reads another's first carries it.
pub(in crate::spl) proof fn lemma_carries_over(was: Lowering, from: Table, me: Lowering, to: Table)
    requires
        goes_on(me, was),
        is_over(to.plan.formal(), from.plan.formal()),
    ensures
        carries(was, from, me, to),
{
    lemma_carries_on(was, me, from);
    assert forall|these: Runs| #[trigger] stops(was, from, these) implies stops(me, to, these) by {
        assert(stops(me, from, these));
        reveal(stops);
        assert forall|w: World, p: means::Plan|
            has_named(w, me) && these(ground(w)) && #[trigger] says_plan(
                to.plan.formal(),
                p,
            ) implies #[trigger] fails(w, p) by {
            lemma_over_fails(w, p);
        }
    }
}

/// So does one that stops wherever it does.
pub(in crate::spl) proof fn lemma_carries_rests(was: Lowering, from: Table, me: Lowering, to: Table)
    requires
        goes_on(me, was),
        rests(to.plan.formal(), from.plan.formal()),
    ensures
        carries(was, from, me, to),
{
    lemma_carries_on(was, me, from);
    assert forall|these: Runs| #[trigger] stops(was, from, these) implies stops(me, to, these) by {
        assert(stops(me, from, these));
        reveal(stops);
    }
}

/// So does one over a plan over it, which pins what its rows run by, or is it.
pub(in crate::spl) proof fn lemma_carries_through(
    was: Lowering,
    from: Table,
    pin: Table,
    me: Lowering,
    to: Table,
)
    requires
        goes_on(me, was),
        pins(from, pin) || pin.plan == from.plan,
        is_over(to.plan.formal(), pin.plan.formal()),
    ensures
        carries(was, from, me, to),
{
    lemma_goes_on_itself(was);
    if pin.plan == from.plan {
        lemma_carries_placed(was, from, pin);
    } else {
        lemma_carries_over(was, from, was, pin);
    }
    lemma_carries_over(was, pin, me, to);
}

/// A table with one new column carries the one it is made of.
pub(in crate::spl) proof fn lemma_carries_put(
    was: Lowering,
    from: Table,
    me: Lowering,
    to: Table,
    name: Text,
    term: Term,
    column: Column,
)
    requires
        goes_on(me, was),
        exists|pin: Table| #[trigger] put_from(from, pin, name, term, column, to),
    ensures
        carries(was, from, me, to),
{
    let pin = choose|pin: Table| #[trigger] put_from(from, pin, name, term, column, to);
    lemma_carries_through(was, from, pin, me, to);
}

/// A table of some first rows carries the one that it keeps them of.
pub(in crate::spl) proof fn lemma_carries_first(
    was: Lowering,
    from: Table,
    me: Lowering,
    to: Table,
    fields: Seq<(Text, formal::Json)>,
)
    requires
        goes_on(me, was),
        is_node(to.plan.formal(), "keep"@, fields),
        fields.len() > 0,
        fields[0] == ("input"@, from.plan.formal()),
        forall|i: int|
            0 < i < fields.len() ==> (#[trigger] fields[i]).0 != "input"@ && fields[i].0 != "node"@,
    ensures
        carries(was, from, me, to),
{
    lemma_node_rests(to.plan.formal(), "keep"@, from.plan.formal(), fields);
    lemma_carries_rests(was, from, me, to);
}

/// The place of a plan says nothing of where it stops.
pub(in crate::spl) proof fn lemma_carries_placed(me: Lowering, from: Table, to: Table)
    requires
        to.plan == from.plan || dressed(to.plan.formal(), from.plan.formal()),
    ensures
        carries(me, from, me, to),
{
    reveal(stops);
    if to.plan != from.plan {
        assert forall|p: means::Plan| #[trigger] says_plan(to.plan.formal(), p) implies says_plan(
            from.plan.formal(),
            p,
        ) by {
            lemma_dressed_plan(to.plan.formal(), from.plan.formal(), p);
        }
    }
}

/// A plan that has got a name stops where it did.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_carries_eased(was: Lowering, from: Table, me: Lowering, to: Table)
    requires
        to.plan == from.plan && me.session.named() == was.session.named() || exists|name: Text|
            !is_named(was.session.named(), name) && name != "main"@ && me.session.named()
                == was.session.named().push((name, from.plan.formal())) && #[trigger] refers(
                to.plan.formal(),
                name,
            ),
    ensures
        carries(was, from, me, to),
{
    reveal(stops);
    let (few, all) = (was.session.named(), me.session.named());
    if !(to.plan == from.plan && all == few) {
        let name = choose|name: Text|
            !is_named(few, name) && name != "main"@ && all == few.push((name, from.plan.formal()))
                && #[trigger] refers(to.plan.formal(), name);
        assert forall|these: Runs| #[trigger] stops(was, from, these) implies stops(
            me,
            to,
            these,
        ) by {
            assert forall|w: World, p: means::Plan|
                has_named(w, me) && these(ground(w)) && #[trigger] says_plan(
                    to.plan.formal(),
                    p,
                ) implies #[trigger] fails(w, p) by {
                lemma_named_fails(w, was, me, from, to, name, these, p);
            }
        }
    }
}

proof fn lemma_named_fails(
    w: World,
    was: Lowering,
    me: Lowering,
    from: Table,
    to: Table,
    name: Text,
    these: Runs,
    p: means::Plan,
)
    requires
        has_named(w, me),
        these(ground(w)),
        stops(was, from, these),
        me.session.named() == was.session.named().push((name, from.plan.formal())),
        refers(to.plan.formal(), name),
        says_plan(to.plan.formal(), p),
    ensures
        fails(w, p),
{
    let (few, all) = (was.session.named(), me.session.named());
    crate::told::plans::lemma_a_ref(to.plan.formal(), name, p);
    assert(all[few.len() as int] == (name, from.plan.formal()));
    let deeper = w.deeper();
    assert(has_named(deeper, was)) by {
        assert forall|i: int| 0 <= i < few.len() implies {
            let one = #[trigger] few[i];
            deeper.module.plans.contains_key(one.0) && says_plan(one.1, deeper.module.plans[one.0])
        } by {
            assert(few[i] == all[i]);
        }
    }
    assert(ground(deeper) == ground(w));
    let named = w.module.plans[name];
    assert(fails(deeper, named)) by {
        reveal(stops);
    }
    assert forall|at: Scope| #[trigger] gives_table(w, p, at) == Err::<Tuples, Stop>(Stop::Run) by {
        opentide_semantics::equation::ref_is(w, p, at);
        let there = if w.module.once.contains(name) {
            Scope::empty(Site { run: at.site.run, way: seq![Crumb::Plan(name)] })
        } else {
            Scope { site: at.site.at(Crumb::Plan(name)), ..at }
        };
        assert(gives_table(deeper, named, there) == Err::<Tuples, Stop>(Stop::Run));
    }
}

// ---- The last
/// The last plan stops these runs.
pub(in crate::spl) proof fn lemma_last_stops(
    me: Lowering,
    table: Table,
    these: Runs,
    w: World,
    p: means::Plan,
)
    requires
        stops(me, table, these),
        admits(w.module, w.env),
        w.left >= me.session.named().len(),
        forall|i: int|
            0 <= i < me.session.named().len() ==> {
                let one = #[trigger] me.session.named()[i];
                w.module.plans.contains_key(one.0) && says_plan(one.1, w.module.plans[one.0])
            },
        these(ground(w)),
        says_plan(table.plan.formal(), p),
    ensures
        fails(w, p),
{
    reveal(stops);
}

} // verus!
