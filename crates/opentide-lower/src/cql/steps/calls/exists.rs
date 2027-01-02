//! `array:exists()`: whether some element of an array passes a pipeline of filters.
//!
//! What is proved: its predicate holds of a row where `meaning`'s `exists_said` says so.
//! The element goes by the name that the query gives it, in the module as in the
//! meaning, and each filter of the condition is the one that a stage of its kind is
//! proved to be. It is left to the vendor only where `meaning` says nothing of it.
// A glob: the imports of `calls` are those of the ghost build too, which clippy does not see.
#[allow(clippy::wildcard_imports)]
use super::*;
use crate::form::Term;

#[cfg(verus_keep_ghost)]
use opentide_cql::reading::misfits;
use opentide_cql::reading::{Expr, Kind, Stage as Written, Step};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

#[cfg(verus_keep_ghost)]
use crate::made::says;
#[cfg(verus_keep_ghost)]
use crate::placed::each_when;
#[cfg(verus_keep_ghost)]
use crate::told::{alike, lemma_literal_tells, lemma_present_tells, tells, true_when, worth};
use crate::words::Truth;

#[cfg(verus_keep_ghost)]
use super::super::super::DEPTH;
#[cfg(verus_keep_ghost)]
use super::super::super::among::{Holding, all_there, asks_each, some_element};
use super::super::super::expr::filters;
#[cfg(verus_keep_ghost)]
use super::super::super::filter::lemma_connected;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{
    all_said, array_name, bound as bound_to, call_said, captures, condition_said, element,
    element_var, exists_said, literal_of, names_an_element, passed_by, passes_condition,
    pipeline_holds, some_meets, step_holds, step_said,
};
use super::super::super::passing::turned_on;
#[cfg(verus_keep_ghost)]
use super::super::super::passing::{always, leaves, lemma_binds, lemma_misfit, passes_as};
#[cfg(verus_keep_ghost)]
use super::super::super::seen::{Place, one_string};
use super::super::given;
#[cfg(verus_keep_ghost)]
use super::passed::{adds_groups, is_left, is_said, tells_of};

verus! {

/// The parameters of `array:exists()`, by the names that its page gives.
proof fn lemma_parameters()
    ensures
        meaning::is_parameter("array:exists"@, "array"@),
        meaning::is_parameter("array:exists"@, "condition"@),
        meaning::is_parameter("array:exists"@, "var"@),
{
    reveal_strlit("test");
    reveal_strlit("in");
    reveal_strlit("cidr");
    reveal_strlit("wildcard");
    reveal_strlit("regex");
    reveal_strlit("text:contains");
    reveal_strlit("text:startsWith");
    reveal_strlit("text:endsWith");
    reveal_strlit("array:contains");
    reveal_strlit("array:regex");
    reveal_strlit("array:exists");
    assert("in"@.len() == 2 && "test"@.len() == 4 && "cidr"@.len() == 4 && "wildcard"@.len() == 8
        && "regex"@.len() == 5 && "text:contains"@.len() == 13 && "text:startsWith"@.len() == 15
        && "text:endsWith"@.len() == 13 && "array:contains"@.len() == 14 && "array:regex"@.len()
        == 11 && "array:exists"@.len() == 12);
}

/// A parameter that `array:exists()` has is one of the three.
proof fn lemma_its_names(name: Text)
    requires
        meaning::is_parameter("array:exists"@, name),
    ensures
        name == "array"@ || name == "condition"@ || name == "var"@,
{
    lemma_parameters();
    reveal_strlit("test");
    reveal_strlit("in");
    reveal_strlit("cidr");
    reveal_strlit("wildcard");
    reveal_strlit("regex");
    reveal_strlit("text:contains");
    reveal_strlit("text:startsWith");
    reveal_strlit("text:endsWith");
    reveal_strlit("array:contains");
    reveal_strlit("array:regex");
    reveal_strlit("array:exists");
    assert("in"@.len() == 2 && "test"@.len() == 4 && "cidr"@.len() == 4 && "wildcard"@.len() == 8
        && "regex"@.len() == 5 && "text:contains"@.len() == 13 && "text:startsWith"@.len() == 15
        && "text:endsWith"@.len() == 13 && "array:contains"@.len() == 14 && "array:regex"@.len()
        == 11 && "array:exists"@.len() == 12);
}

/// A name that is not written out is that of no element here.
proof fn lemma_unwritten(call: Call, named: Arg)
    requires
        argument(args_of(call), "var"@) == Some(named),
        opentide_cql::reading::arg_written(named) is None,
    ensures
        forall|q: Asked| !#[trigger] meaning::written_out(q, args_of(call), "var"@),
{
}

/// The columns that the condition of an element sees.
spec fn inside(of: Place, var: Text) -> Place {
    Place {
        cols: Layout {
            elements: of.cols.elements.insert(var, var),
            around: of.cols.around.push(var),
            event: meaning::Event::Lost,
            ..of.cols
        },
        ..of
    }
}

/// What the condition asks of an element is asked of it at its place in the module.
proof fn lemma_inside(
    of: Place,
    q: Asked,
    w: World,
    s: Scope,
    here: Scope,
    i: nat,
    var: Text,
    u: Value,
)
    requires
        of.sees(q, w, s),
        alike(here, s),
        one_string(u),
        forall|other: Text| #[trigger]
            of.cols.elements.contains_key(other) && other != var ==> of.cols.elements[other] != var,
    ensures
        inside(of, var).sees(bound_to(q, var, u), w, here.element(i, var, u)),
{
    let (to, at) = (bound_to(q, var, u), here.element(i, var, u));
    assert forall|name: Text| meaning::read(to, name) == #[trigger] meaning::read(q, name) by {}
    assert forall|name: Text| #[trigger] to.cols.elements.contains_key(name) implies {
        let of_it = to.cols.elements[name];
        to.held.contains_key(of_it) && at.elements.contains_key(of_it) && at.elements[of_it]
            == to.held[of_it] && one_string(to.held[of_it])
    } by {
        if name != var {
            assert(q.cols.elements.contains_key(name));
        }
    }
}

/// Whether some element meets a condition, where every element is a value.
proof fn lemma_exists(q: Asked, array: Text, meets: spec_fn(Value) -> bool, hold: Holding)
    requires
        all_there(q, array),
        forall|u: Value| #[trigger] hold(q, u) == (!(u is Missing) && meets(u)),
    ensures
        some_meets(q, array, meets) == some_element(q, array, hold),
{
    hide(element);
    if some_element(q, array, hold) {
        let i = choose|i: int| (#[trigger] element(q, array, i)) matches Some(v) && hold(q, v);
        assert(meets(element(q, array, i)->0));
        assert(some_meets(q, array, meets));
    }
    if some_meets(q, array, meets) {
        let i = choose|i: int| (#[trigger] element(q, array, i)) matches Some(v) && meets(v);
        assert(hold(q, element(q, array, i)->0));
        assert(some_element(q, array, hold));
    }
}

/// A test of an element that is there.
proof fn lemma_and_there(
    w: World,
    made: Predicate,
    there: Predicate,
    value: Term,
    test: Predicate,
    at: Scope,
    u: Value,
    holds: bool,
)
    requires
        worth(w, value, at, u),
        one_string(u),
        true_when(w, test, at, holds),
        forall|p: means::Predicate| #[trigger]
            says(there.formal(), p) ==> (p matches means::Predicate::Present(x, empty) && says_term(
                value.formal(),
                x,
            ) && empty == means::Choice::Set(false)),
        forall|p: means::Predicate| #[trigger]
            says(made.formal(), p) ==> (p matches means::Predicate::All(ps)
                && crate::made::each_says(seq![there, test], ps)),
    ensures
        true_when(w, made, at, !(u is Missing) && holds),
{
    assert(true_when(w, there, at, !(u is Missing))) by {
        assert forall|p: means::Predicate| #[trigger] says(there.formal(), p) implies tells(
            w,
            p,
            at,
            !(u is Missing),
        ) by {
            lemma_present_tells(w, p->Present_0, at, u);
        }
    }
    let hold = seq![!(u is Missing), holds];
    assert(each_when(w, seq![there, test], at, hold));
    lemma_connected(w, made, seq![there, test], true, at, hold);
    assert(hold[0] == !(u is Missing) && hold[1] == holds);
}

/// What `array:exists()` says of a row is whether some element meets its condition.
#[verifier::spinoff_prover]
proof fn lemma_says_exists(
    q: Asked,
    args: Seq<(Text, Arg)>,
    array: Text,
    var: Text,
    condition: Arg,
    depth: nat,
    hold: Holding,
)
    requires
        depth + 1 < DEPTH,
        array_name(q, args) == Some(array),
        element_var(q, args, array) == Some(var),
        argument(args, "condition"@) == Some(condition),
        names_an_element(q, var),
        condition_said(bound_to(q, var, Value::Missing), condition, depth + 1),
        all_there(q, array),
        forall|u: Value| #[trigger]
            hold(q, u) == (!(u is Missing) && passed_by(q, var, condition, depth + 1)(u)),
    ensures
        exists_said(q, args, depth) == Some(some_element(q, array, hold)),
{
    hide(element);
    hide(array_name);
    hide(element_var);
    hide(argument);
    hide(passes_condition);
    hide(some_element);
    hide(some_meets);
    let meets = passed_by(q, var, condition, depth + 1);
    lemma_exists(q, array, meets, hold);
    assert(exists_said(q, args, depth) == Some(some_meets(q, array, meets)));
}

/// What a condition says of an element is what it says where the element is bound.
proof fn lemma_passed_by(q: Asked, var: Text, condition: Arg, depth: nat, u: Value)
    ensures
        passed_by(q, var, condition, depth)(u) == passes_condition(
            bound_to(q, var, u),
            condition,
            depth,
        ),
{
    hide(meaning::truth);
    hide(meaning::arg_truth);
    hide(pipeline_holds);
    hide(bound_to);
}

/// The test of an element, that it is there and passes, asks each what `hold` says.
proof fn lemma_asks(
    of: Place,
    made: Predicate,
    there: Predicate,
    value: Term,
    passes: Predicate,
    var: Text,
    condition: Arg,
    depth: nat,
    hold: Holding,
)
    requires
        forall|other: Text| #[trigger]
            of.cols.elements.contains_key(other) && other != var ==> of.cols.elements[other] != var,
        forall|w: World, here: Scope, i: nat, v: Value|
            #![trigger worth(w, value, here.element(i, var, v), v)]
            worth(w, value, here.element(i, var, v), v),
        forall|q: Asked, w: World, s: Scope| #[trigger]
            inside(of, var).sees(q, w, s) ==> true_when(
                w,
                passes,
                s,
                passes_condition(q, condition, depth),
            ),
        forall|p: means::Predicate| #[trigger]
            says(there.formal(), p) ==> (p matches means::Predicate::Present(x, empty) && says_term(
                value.formal(),
                x,
            ) && empty == means::Choice::Set(false)),
        forall|p: means::Predicate| #[trigger]
            says(made.formal(), p) ==> (p matches means::Predicate::All(ps)
                && crate::made::each_says(seq![there, passes], ps)),
        forall|q: Asked, u: Value| #[trigger]
            hold(q, u) == (!(u is Missing) && passed_by(q, var, condition, depth)(u)),
    ensures
        asks_each(of, made, var, hold),
{
    hide(passes_condition);
    hide(passed_by);
    assert forall|q: Asked, w: World, s: Scope, here: Scope, i: nat, u: Value|
        #![trigger of.sees(q, w, s), here.element(i, var, u)]
        of.sees(q, w, s) && alike(here, s) && one_string(u) implies true_when(
        w,
        made,
        here.element(i, var, u),
        hold(q, u),
    ) by {
        let at = here.element(i, var, u);
        lemma_inside(of, q, w, s, here, i, var, u);
        let holds = passes_condition(bound_to(q, var, u), condition, depth);
        lemma_passed_by(q, var, condition, depth, u);
        assert(true_when(w, passes, at, holds));
        assert(worth(w, value, at, u));
        lemma_and_there(w, made, there, value, passes, at, u, holds);
    }
}

/// Whether this is said wherever the row is seen.
spec fn wherever(of: Place, said: spec_fn(Asked) -> bool) -> bool {
    forall|q: Asked, w: World, s: Scope| #[trigger] of.sees(q, w, s) ==> said(q)
}

/// Whether it is said of no row of these columns.
spec fn nowhere(of: Place, said: spec_fn(Asked) -> bool) -> bool {
    forall|q: Asked| q.cols == of.cols ==> !(#[trigger] said(q))
}

/// Whether nothing is said of a stage at a row of these columns.
#[verifier::opaque]
spec fn step_left(of: Place, step: Step, depth: nat) -> bool {
    forall|q: Asked| q.cols == of.cols ==> !(#[trigger] step_said(q, step, depth))
}

/// It is not where its call is the vendor's.
proof fn lemma_step_left(of: Place, step: Step, call: Call, depth: nat)
    requires
        step.is == Written::Call(call) || step.is == Written::Not(call),
        is_left(of, call, depth) || meaning::adds_fields(call),
    ensures
        step_left(of, step, depth),
{
    reveal(step_left);
    assert forall|q: Asked| q.cols == of.cols implies !(#[trigger] step_said(q, step, depth)) by {
        assert(is_left(of, call, depth) ==> !call_said(q, call, depth));
    }
}

/// Nor is it of a stage that is no filter, a call with `!` inside it, or `!regex()` that
/// may keep every event.
proof fn lemma_no_step(of: Place, step: Step, depth: nat)
    requires
        match step.is {
            Written::Filter(filter) => captures::named_groups(filter, depth).len() > 0,
            Written::Call(call) => call.negated,
            Written::Not(call) => call.name@ == "regex"@ && forall|q: Asked| #[trigger]
                meaning::flag(q, args_of(call), "strict"@, true) != Some(true),
            _ => true,
        },
    ensures
        step_left(of, step, depth),
{
    reveal(step_left);
    assert forall|q: Asked| q.cols == of.cols implies !(#[trigger] step_said(q, step, depth)) by {
        if let Written::Not(call) = step.is {
            assert(meaning::flag(q, args_of(call), "strict"@, true) != Some(true));
        }
    }
}

/// Nothing is said of a pipeline with a stage of which nothing is.
proof fn lemma_pipeline_left(of: Place, condition: Arg, x: Expr, pipeline: Pipeline, depth: nat)
    requires
        condition.is == Given::Expr(x),
        x.is == Kind::Subquery(Some(pipeline)),
        nowhere(of, |q: Asked| all_said(q, pipeline.steps@, depth)),
    ensures
        nowhere(of, |q: Asked| condition_said(q, condition, depth)),
{
    let said = |q: Asked| condition_said(q, condition, depth);
    assert forall|q: Asked| q.cols == of.cols implies !(#[trigger] said(q)) by {
        assert(!(|q: Asked| all_said(q, pipeline.steps@, depth))(q));
        assert(!condition_said(q, condition, depth));
    }
}

/// What a condition is said of is said of an element that has no value too.
proof fn lemma_said_inside(of: Place, var: Text, condition: Arg, depth: nat)
    requires
        wherever(inside(of, var), |q: Asked| condition_said(q, condition, depth)),
        var.len() > 0,
        forall|other: Text| #[trigger]
            of.cols.elements.contains_key(other) && other != var ==> of.cols.elements[other] != var,
    ensures
        forall|q: Asked, w: World, s: Scope| #[trigger]
            of.sees(q, w, s) ==> names_an_element(q, var) && condition_said(
                bound_to(q, var, Value::Missing),
                condition,
                depth,
            ),
{
    hide(condition_said);
    assert forall|q: Asked, w: World, s: Scope| #[trigger]
        of.sees(q, w, s) implies names_an_element(q, var) && condition_said(
        bound_to(q, var, Value::Missing),
        condition,
        depth,
    ) by {
        lemma_inside(of, q, w, s, s, 0, var, Value::Missing);
        let to = bound_to(q, var, Value::Missing);
        assert(inside(of, var).sees(to, w, s.element(0, var, Value::Missing)));
        assert((|q: Asked| condition_said(q, condition, depth))(to));
    }
}

/// Whether `array:exists()` is given what its page leaves open.
#[verifier::opaque]
spec fn exists_left(of: Place, call: Call, depth: nat) -> bool {
    leaves(of, call, "array:exists"@, |q: Asked| exists_said(q, args_of(call), depth))
}

/// It is with an argument twice.
proof fn lemma_exists_only(of: Place, call: Call, names: Seq<&str>, depth: nat)
    requires
        names =~= seq!["array", "condition", "var"],
        call.stray || exists|i: int| #[trigger] misfits(call.args@, names, i),
    ensures
        exists_left(of, call, depth),
{
    reveal(exists_left);
    if !call.stray && meaning::binds("array:exists"@, args_of(call)) {
        lemma_parameters();
        let i = choose|i: int| #[trigger] misfits(call.args@, names, i);
        lemma_misfit(call, "array:exists"@, names, i);
        assert(names[0]@ == "array"@ && names[1]@ == "condition"@ && names[2]@ == "var"@);
        lemma_its_names(args_of(call)[i].0);
    }
}

/// It is without an array or a condition, with a name for the element that is not written
/// out, and with a name that can't be one.
#[verifier::rlimit(60)]
proof fn lemma_exists_left(of: Place, call: Call, depth: nat)
    requires
        ({
            let args = args_of(call);
            ||| forall|q: Asked| (#[trigger] array_name(q, args)) is None
            ||| argument(args, "condition"@) is None
            ||| argument(args, "var"@) is Some && forall|q: Asked|
                !#[trigger] meaning::written_out(q, args, "var"@)
            ||| exists|array: Text, var: Text| #[trigger]
                goes_by(of, args, array, var) && no_element(of, var)
        }),
    ensures
        exists_left(of, call, depth),
{
    hide(condition_said);
    hide(some_meets);
    hide(passed_by);
    reveal(exists_left);
    let args = args_of(call);
    assert forall|q: Asked| q.cols == of.cols implies (#[trigger] exists_said(
        q,
        args,
        depth,
    )) is None by {
        let named = meaning::written_out(q, args, "var"@) && array_name(q, args) is Some;
        if exists|array: Text, var: Text| #[trigger]
            goes_by(of, args, array, var) && no_element(of, var) {
            let (array, var) = choose|array: Text, var: Text| #[trigger]
                goes_by(of, args, array, var) && no_element(of, var);
            assert(array_name(q, args) == Some(array));
            assert(element_var(q, args, array) == Some(var));
            assert(!names_an_element(q, var));
        }
    }
}

/// Whether the call's array is this one and its elements go by this name.
spec fn goes_by(of: Place, args: Seq<(Text, Arg)>, array: Text, var: Text) -> bool {
    &&& forall|q: Asked| #[trigger] array_name(q, args) == Some(array)
    &&& forall|q: Asked| #[trigger] element_var(q, args, array) == Some(var)
}

/// Whether no element can go by this name among these columns.
spec fn no_element(of: Place, var: Text) -> bool {
    var.len() == 0 || exists|other: Text| #[trigger]
        of.cols.elements.contains_key(other) && other != var && of.cols.elements[other] == var
}

/// It is with a condition of which nothing is said here.
proof fn lemma_condition_left(
    of: Place,
    call: Call,
    array: Text,
    var: Text,
    condition: Arg,
    depth: nat,
)
    requires
        argument(args_of(call), "condition"@) == Some(condition),
        goes_by(of, args_of(call), array, var),
        nowhere(inside(of, var), |q: Asked| condition_said(q, condition, depth + 1)),
    ensures
        exists_left(of, call, depth),
{
    hide(some_meets);
    hide(passed_by);
    reveal(exists_left);
    let args = args_of(call);
    assert forall|q: Asked| q.cols == of.cols implies (#[trigger] exists_said(
        q,
        args,
        depth,
    )) is None by {
        assert(array_name(q, args) == Some(array));
        assert(element_var(q, args, array) == Some(var));
        let to = bound_to(q, var, Value::Missing);
        assert(to.cols == inside(of, var).cols);
        assert(!(|q: Asked| condition_said(q, condition, depth + 1))(to));
    }
}

/// What is asked of each element: that it is there, and that it passes.
spec fn holding(var: Text, condition: Arg, depth: nat) -> Holding {
    |q: Asked, u: Value| !(u is Missing) && passed_by(q, var, condition, depth)(u)
}

/// A call of these parameters, each once, is one that is read.
proof fn lemma_given(call: Call, parameters: Seq<&str>)
    requires
        opentide_cql::reading::each_once(call.args@, parameters),
        parameters =~= seq!["array", "condition", "var"],
    ensures
        meaning::binds("array:exists"@, args_of(call)),
{
    lemma_parameters();
    assert forall|k: int| 0 <= k < parameters.len() implies meaning::is_parameter(
        "array:exists"@,
        (#[trigger] parameters[k])@,
    ) by {
        assert(k == 0 || k == 1 || k == 2);
    }
    lemma_binds(call, "array:exists"@, parameters);
}

/// The name that a "var" writes is the one that the elements go by.
proof fn lemma_named_element(call: Call, named: Arg, array: Text, var: Text)
    requires
        argument(args_of(call), "var"@) == Some(named),
        opentide_cql::reading::arg_written(named) == Some(var),
    ensures
        forall|q: Asked| #[trigger] element_var(q, args_of(call), array) == Some(var),
{
    assert(always(named, var));
    assert forall|q: Asked| #[trigger] element_var(q, args_of(call), array) == Some(var) by {
        assert(literal_of(q, args_of(call), "var"@) == Some(var));
        assert(meaning::written_out(q, args_of(call), "var"@));
    }
}

/// The predicate of `array:exists()` holds where its meaning does.
#[verifier::spinoff_prover]
proof fn lemma_concludes(
    of: Place,
    r: Predicate,
    args: Seq<(Text, Arg)>,
    array: Text,
    var: Text,
    condition: Arg,
    depth: nat,
    hold: Holding,
)
    requires
        depth + 1 < DEPTH,
        forall|q: Asked| #[trigger] array_name(q, args) == Some(array),
        forall|q: Asked| #[trigger] element_var(q, args, array) == Some(var),
        forall|q: Asked, w: World, s: Scope| #[trigger]
            of.sees(q, w, s) ==> names_an_element(q, var) && condition_said(
                bound_to(q, var, Value::Missing),
                condition,
                depth + 1,
            ),
        argument(args, "condition"@) == Some(condition),
        forall|q: Asked, w: World, s: Scope| #[trigger]
            of.sees(q, w, s) ==> true_when(w, r, s, some_element(q, array, hold)) && all_there(
                q,
                array,
            ),
        forall|q: Asked, u: Value| #[trigger]
            hold(q, u) == (!(u is Missing) && passed_by(q, var, condition, depth + 1)(u)),
    ensures
        passes_as(of, r, |q: Asked| exists_said(q, args, depth)),
{
    hide(exists_said);
    hide(array_name);
    hide(element_var);
    hide(argument);
    hide(passed_by);
    hide(some_element);
    hide(all_there);
    let said = |q: Asked| exists_said(q, args, depth);
    assert forall|q: Asked, w: World, s: Scope| #[trigger] of.sees(q, w, s) implies (said(
        q,
    ) matches Some(b) && true_when(w, r, s, b)) by {
        assert(array_name(q, args) == Some(array));
        assert(element_var(q, args, array) == Some(var));
        lemma_says_exists(q, args, array, var, condition, depth, hold);
    }
}

} // verus!
#[verus_verify]
impl Lowerer<'_> {
    /// `array:exists()`: "at least one element" passes the condition. Its arguments stand
    /// one deeper than the call, and are read there.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            0 < old(self).depth < DEPTH,
        ensures
            final(self).as_before(*old(self)),
            r matches Some(p) ==> !call.stray && meaning::binds("array:exists"@, args_of(*call))
                && passes_as(old(self).place(*cols), p, |q: Asked| exists_said(q, args_of(*call), (old(self).depth - 1) as nat)),
            r is None ==> leaves(old(self).place(*cols), *call, "array:exists"@, |q: Asked| exists_said(q, args_of(*call), (old(self).depth - 1) as nat)),
        decreases meaning::room(old(self).depth as nat), 20nat,
    )]
    pub(in crate::cql) fn array_exists(
        &mut self,
        call: &Call,
        cols: &Columns,
    ) -> Option<Predicate> {
        proof_decl! {
            let ghost place = old(self).place(*cols);
            let ghost depth = (old(self).depth - 1) as nat;
        }
        let outcome = self.array(call, "array");
        proof! {
            reveal(exists_left);
            if outcome is None {
                lemma_exists_left(place, *call, depth);
            }
        }
        let name = outcome?;
        let parameters = ["array", "condition", "var"];
        if !call.only(&parameters) {
            proof! { lemma_exists_only(place, *call, parameters@, depth); }
            return None;
        }
        let outcome = given(call, "condition");
        proof! {
            if outcome is None {
                lemma_exists_left(place, *call, depth);
            }
        }
        let condition = outcome?;
        proof! { lemma_given(*call, parameters@); }
        // Without "var" the elements go by the name of the array.
        let var = match given(call, "var") {
            None => name.clone(),
            Some(named) => {
                let outcome = named.literal();
                proof! {
                    if outcome is None {
                        lemma_unwritten(*call, *named);
                        lemma_exists_left(place, *call, depth);
                    }
                }
                let var = outcome?;
                proof! { lemma_named_element(*call, *named, name@, var@); }
                var
            }
        };
        proof! { assert(goes_by(place, args_of(*call), name@, var@)); }
        // A module has no element without a name, or two of one name at a place.
        if var.as_str() == "" || cols.taken(&var) {
            proof! {
                reveal_strlit("");
                assert(no_element(place, var@));
                lemma_exists_left(place, *call, depth);
            }
            return None;
        }
        let outcome = self.element_test_of(condition, &var, cols, call.at);
        proof! {
            if outcome is None {
                lemma_condition_left(place, *call, name@, var@, *condition, depth);
            }
        }
        let test = outcome?;
        proof! {
            assert(var@.len() > 0) by {
                reveal_strlit("");
                assert(var@.len() == 0 ==> var@ =~= ""@);
            }
            lemma_said_inside(place, var@, *condition, depth + 1);
        }
        proof_decl! {
            let ghost hold = holding(var@, *condition, depth + 1);
        }
        proof_with! { Ghost(hold) }
        let r = self.some_of_array(&name, &var, test, cols, call.at);
        proof! {
            lemma_concludes(place, r, args_of(*call), name@, var@, *condition, depth, hold);
        }
        Some(r)
    }

    /// Whether an element is there and passes the condition.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
            forall|other: Text| #[trigger] cols.layout().elements.contains_key(other) && other != var@
                ==> cols.layout().elements[other] != var@,
        ensures
            final(self).as_before(*old(self)),
            r matches Some(p) ==> asks_each(old(self).place(*cols), p, var@, holding(var@, *condition, old(self).depth as nat))
                && wherever(inside(old(self).place(*cols), var@), |q: Asked| condition_said(q, *condition, old(self).depth as nat)),
            r is None ==> nowhere(inside(old(self).place(*cols), var@), |q: Asked| condition_said(q, *condition, old(self).depth as nat)),
        decreases meaning::room(old(self).depth as nat), 19nat,
    )]
    fn element_test_of(
        &mut self,
        condition: &Arg,
        var: &str,
        cols: &Columns,
        at: ByteSpan,
    ) -> Option<Predicate> {
        let inner = cols.around_element(var);
        proof! { assert(old(self).place(inner) == inside(old(self).place(*cols), var@)); }
        let passes = self.element_passes(condition, &inner)?;
        proof_decl! { let ghost first = passes; }
        let held = self.element_term(var, at);
        proof_decl! { let ghost one = held; }
        let made = Predicate::present(held);
        let there = placed::put(&self.s, made, at);
        proof_decl! { let ghost present = there; }
        let tests = vec![there, passes];
        proof! { assert(tests@ =~= seq![present, first]); }
        let test = Predicate::all(tests);
        proof! {
            let place = old(self).place(*cols);
            let depth = old(self).depth as nat;
            assert(old(self).place(inner) == inside(place, var@));
            lemma_asks(place, test, present, one, first, var@, *condition, depth, holding(var@, *condition, depth));
        }
        Some(test)
    }

    /// The condition as `array:filter()` asks it of each element, which is there:
    /// [`Lowerer::element_passes`] where the element goes by its name.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
            forall|other: Text| #[trigger] cols.layout().elements.contains_key(other) && other != var@
                ==> cols.layout().elements[other] != var@,
        ensures
            final(self).as_before(*old(self)),
            r matches Some(p) ==> forall|q: Asked, w: World, s: Scope, here: Scope, i: nat, u: Value|
                #![trigger old(self).place(*cols).sees(q, w, s), here.element(i, var@, u)]
                old(self).place(*cols).sees(q, w, s) && crate::told::alike(here, s) && one_string(u) ==> true_when(
                    w,
                    p,
                    here.element(i, var@, u),
                    passes_condition(bound_to(q, var@, u), *condition, old(self).depth as nat),
                ),
    )]
    pub(super) fn element_filter(
        &mut self,
        condition: &Arg,
        var: &str,
        cols: &Columns,
    ) -> Option<Predicate> {
        let inner = cols.around_element(var);
        proof! { assert(old(self).place(inner) == inside(old(self).place(*cols), var@)); }
        let r = self.element_passes(condition, &inner)?;
        proof! {
            let of = old(self).place(*cols);
            let depth = old(self).depth as nat;
            assert forall|q: Asked, w: World, s: Scope, here: Scope, i: nat, u: Value|
                #![trigger of.sees(q, w, s), here.element(i, var@, u)]
                of.sees(q, w, s) && crate::told::alike(here, s) && one_string(u) implies true_when(
                    w,
                    r,
                    here.element(i, var@, u),
                    passes_condition(bound_to(q, var@, u), *condition, depth),
                ) by {
                lemma_inside(of, q, w, s, here, i, var@, u);
                let p = bound_to(q, var@, u);
                assert(old(self).place(inner).sees(p, w, here.element(i, var@, u)));
            }
        }
        Some(r)
    }

    /// The first `count` stages of a pipeline of tests, asked of an element that goes by
    /// `var`: each has to hold.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
            0 < count <= steps@.len(),
            forall|other: Text| #[trigger] cols.layout().elements.contains_key(other) && other != var@
                ==> cols.layout().elements[other] != var@,
        ensures
            final(self).as_before(*old(self)),
            r matches Some(p) ==> forall|q: Asked, w: World, s: Scope, here: Scope, i: nat, u: Value|
                #![trigger old(self).place(*cols).sees(q, w, s), here.element(i, var@, u)]
                old(self).place(*cols).sees(q, w, s) && crate::told::alike(here, s) && one_string(u) ==> true_when(
                    w,
                    p,
                    here.element(i, var@, u),
                    forall|j: int| 0 <= j < count ==> step_holds(bound_to(q, var@, u), #[trigger] steps@[j], old(self).depth as nat),
                ),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn element_tests(
        &mut self,
        steps: &[Step],
        count: usize,
        var: &str,
        cols: &Columns,
    ) -> Option<Predicate> {
        let inner = cols.around_element(var);
        proof! { assert(old(self).place(inner) == inside(old(self).place(*cols), var@)); }
        proof_decl! {
            let ghost was = *self;
            let ghost place = old(self).place(inner);
            let ghost depth = old(self).depth as nat;
        }
        let mut tests: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                crate::cql::steps::pending_holds(),
                i <= count <= steps@.len(),
                tests@.len() == i,
                self.as_before(was),
                was == *old(self),
                place == was.place(inner),
                depth == was.depth,
                was.depth < DEPTH,
                each_tells(place, tests@, steps@, depth),
            decreases count - i,
        ))]
        while i < count {
            let test = self.step_passes(&steps[i], &inner)?;
            proof! { lemma_tells_step(place, test, steps@[i as int], depth); }
            tests.push(test);
            i += 1;
        }
        proof_decl! { let ghost given = tests@; }
        let r = match tests.len() {
            1 => tests.swap_remove(0),
            _ => Predicate::all(tests),
        };
        proof! {
            let of = old(self).place(*cols);
            assert forall|q: Asked, w: World, s: Scope, here: Scope, k: nat, u: Value|
                #![trigger of.sees(q, w, s), here.element(k, var@, u)]
                of.sees(q, w, s) && crate::told::alike(here, s) && one_string(u) implies true_when(
                    w,
                    r,
                    here.element(k, var@, u),
                    forall|j: int| 0 <= j < count ==> step_holds(bound_to(q, var@, u), #[trigger] steps@[j], depth),
                ) by {
                lemma_inside(of, q, w, s, here, k, var@, u);
                let p = bound_to(q, var@, u);
                let at = here.element(k, var@, u);
                assert(place.sees(p, w, at));
                let hold = Seq::new(count as nat, |j: int| step_holds(p, steps@[j], depth));
                assert forall|j: int| 0 <= j < count implies true_when(w, #[trigger] given[j], at, hold[j]) by {
                    lemma_true_of_step(place, given[j], steps@[j], depth, p, w, at);
                }
                let all = forall|j: int| 0 <= j < hold.len() ==> #[trigger] hold[j];
                if count == 1 {
                    assert(r == given[0]);
                    assert(all == hold[0]);
                } else {
                    lemma_connected(w, r, given, true, at, hold);
                }
                assert(all == (forall|j: int| 0 <= j < count ==> step_holds(p, #[trigger] steps@[j], depth))) by {
                    if all {
                        assert forall|j: int| 0 <= j < count implies step_holds(p, #[trigger] steps@[j], depth) by {
                            assert(hold[j]);
                        }
                    }
                }
            }
        }
        Some(r)
    }

    /// An expression as the value of a field, asked of an element that goes by `var`.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            forall|other: Text| #[trigger] cols.layout().elements.contains_key(other) && other != var@
                ==> cols.layout().elements[other] != var@,
        ensures
            final(self).as_before(*old(self)),
            forall|q: Asked, w: World, s: Scope, here: Scope, i: nat, u: Value|
                #![trigger old(self).place(*cols).sees(q, w, s), here.element(i, var@, u)]
                old(self).place(*cols).sees(q, w, s) && crate::told::alike(here, s) && one_string(u) ==> {
                    &&& worth(w, r, here.element(i, var@, u), meaning::value(bound_to(q, var@, u), *expr, old(self).depth as nat))
                    &&& one_string(meaning::value(bound_to(q, var@, u), *expr, old(self).depth as nat))
                },
    )]
    pub(super) fn element_value(&mut self, expr: &Expr, var: &str, cols: &Columns) -> Term {
        let inner = cols.around_element(var);
        proof! { assert(old(self).place(inner) == inside(old(self).place(*cols), var@)); }
        let r = self.value(expr, &inner).0;
        proof! {
            let of = old(self).place(*cols);
            let depth = old(self).depth as nat;
            assert forall|q: Asked, w: World, s: Scope, here: Scope, k: nat, u: Value|
                #![trigger of.sees(q, w, s), here.element(k, var@, u)]
                of.sees(q, w, s) && crate::told::alike(here, s) && one_string(u) implies {
                    &&& worth(w, r, here.element(k, var@, u), meaning::value(bound_to(q, var@, u), *expr, depth))
                    &&& one_string(meaning::value(bound_to(q, var@, u), *expr, depth))
                } by {
                lemma_inside(of, q, w, s, here, k, var@, u);
                assert(old(self).place(inner).sees(bound_to(q, var@, u), w, here.element(k, var@, u)));
            }
        }
        r
    }

    /// The condition of an element: a pipeline of filters, or one filter's call.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
        ensures
            final(self).as_before(*old(self)),
            r matches Some(p) ==> tells_of(old(self).place(*cols), p, |q: Asked| passes_condition(q, *of, old(self).depth as nat))
                && wherever(old(self).place(*cols), |q: Asked| condition_said(q, *of, old(self).depth as nat)),
            r is None ==> nowhere(old(self).place(*cols), |q: Asked| condition_said(q, *of, old(self).depth as nat)),
        decreases meaning::room(old(self).depth as nat), 18nat,
    )]
    fn element_passes(&mut self, of: &Arg, cols: &Columns) -> Option<Predicate> {
        let Given::Expr(expr) = &of.is else {
            return None;
        };
        let made = match &expr.is {
            Kind::Subquery(Some(pipeline)) => {
                let outcome = self.all_pass(pipeline, cols);
                proof! {
                    if outcome is None {
                        lemma_pipeline_left(old(self).place(*cols), *of, *expr, *pipeline, old(self).depth as nat);
                    }
                }
                outcome?
            }
            Kind::Call(call) => {
                // A function that is no filter gives a value, which is no condition.
                if !filters(call.name.as_str()) {
                    return None;
                }
                self.predicate(expr, cols)
            }
            _ => return None,
        };
        Some(placed::put(&self.s, made, of.at))
    }

    /// Every stage of a pipeline that has nothing but filters.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
        ensures
            final(self).as_before(*old(self)),
            r matches Some(p) ==> tells_of(old(self).place(*cols), p, |q: Asked| pipeline_holds(q, *pipeline, old(self).depth as nat))
                && wherever(old(self).place(*cols), |q: Asked| all_said(q, pipeline.steps@, old(self).depth as nat)),
            r is None ==> nowhere(old(self).place(*cols), |q: Asked| all_said(q, pipeline.steps@, old(self).depth as nat)),
        decreases meaning::room(old(self).depth as nat), 17nat,
    )]
    fn all_pass(&mut self, pipeline: &Pipeline, cols: &Columns) -> Option<Predicate> {
        proof_decl! {
            let ghost was = *self;
            let ghost place = old(self).place(*cols);
            let ghost depth = old(self).depth as nat;
            let ghost steps = pipeline.steps@;
        }
        let mut tests: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                crate::cql::steps::pending_holds(),
                i <= steps.len(),
                steps == pipeline.steps@,
                tests@.len() == i,
                self.as_before(was),
                was == *old(self),
                place == was.place(*cols),
                depth == was.depth,
                was.depth < DEPTH,
                each_tells(place, tests@, steps, depth),
            decreases steps.len() - i,
        ))]
        while i < pipeline.steps.len() {
            let outcome = self.step_passes(&pipeline.steps[i], cols);
            proof! {
                if outcome is None {
                    lemma_one_left(place, steps, i as int, depth);
                }
            }
            let test = outcome?;
            proof! { lemma_tells_step(place, test, steps[i as int], depth); }
            tests.push(test);
            i += 1;
        }
        proof! {
            lemma_each_said(place, tests@, steps, depth);
        }
        proof_with! { Ghost(place), Ghost(*pipeline), Ghost(depth) }
        let r = every_test(tests);
        Some(r)
    }

    /// One stage that is a filter. One that adds columns, or is no filter, is the vendor's.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
        ensures
            final(self).as_before(*old(self)),
            r matches Some(p) ==> tells_of(old(self).place(*cols), p, |q: Asked| step_holds(q, *step, old(self).depth as nat))
                && step_is_said(old(self).place(*cols), *step, old(self).depth as nat),
            r is None ==> step_left(old(self).place(*cols), *step, old(self).depth as nat),
        decreases meaning::room(old(self).depth as nat), 16nat,
    )]
    fn step_passes(&mut self, step: &Step, cols: &Columns) -> Option<Predicate> {
        match &step.is {
            Written::Filter(filter) => {
                let cond = self.condition(filter, cols);
                if !cond.extracts.is_empty() {
                    proof! { lemma_no_step(old(self).place(*cols), *step, old(self).depth as nat); }
                    return None;
                }
                Some(placed::put(&self.s, cond.test, filter.at))
            }
            Written::Call(call) => {
                if call.negated {
                    proof! { lemma_no_step(old(self).place(*cols), *step, old(self).depth as nat); }
                    return None;
                }
                let outcome = self.call_passes(call, cols);
                proof! {
                    if outcome is None {
                        lemma_step_left(old(self).place(*cols), *step, *call, old(self).depth as nat);
                    }
                }
                outcome
            }
            Written::Not(call) => {
                // "No page says what `!` makes of" a `regex()` that keeps every event.
                if call.name.as_str() == "regex" {
                    let strict = turned_on(call, "strict", true);
                    if !matches!(strict, Some(true)) {
                        proof! {
                            reveal(crate::cql::passing::flag_unsaid);
                            lemma_no_step(old(self).place(*cols), *step, old(self).depth as nat);
                        }
                        return None;
                    }
                }
                let outcome = self.call_passes(call, cols);
                proof! {
                    if outcome is None {
                        lemma_step_left(old(self).place(*cols), *step, *call, old(self).depth as nat);
                    }
                    lemma_turns(*call, old(self).depth as nat);
                }
                let test = outcome?;
                Some(self.not_at(test, call.at, step.at))
            }
            _ => {
                proof! { lemma_no_step(old(self).place(*cols), *step, old(self).depth as nat); }
                None
            }
        }
    }

    /// The call of a filter that adds no columns.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
        ensures
            final(self).as_before(*old(self)),
            r matches Some(p) ==> tells_of(old(self).place(*cols), p, says_call(*call, false, old(self).depth as nat))
                && is_said(old(self).place(*cols), *call, old(self).depth as nat) && !meaning::adds_fields(*call),
            r is None ==> is_left(old(self).place(*cols), *call, old(self).depth as nat) || meaning::adds_fields(*call),
        decreases meaning::room(old(self).depth as nat), 2nat,
    )]
    pub(in crate::cql) fn call_passes(&mut self, call: &Call, cols: &Columns) -> Option<Predicate> {
        let cond = self.filter_call(call, cols)?;
        if !cond.extracts.is_empty() {
            return None;
        }
        Some(cond.test)
    }
}

/// The test of a pipeline of filters, from those of its stages: each has to hold.
#[verus_spec(r =>
    with Ghost(place): Ghost<Place>, Ghost(pipeline): Ghost<Pipeline>, Ghost(depth): Ghost<nat>
    requires
        tests@.len() == pipeline.steps@.len(),
        each_tells(place, tests@, pipeline.steps@, depth),
    ensures
        tells_of(place, r, |q: Asked| pipeline_holds(q, pipeline, depth)),
)]
fn every_test(tests: Vec<Predicate>) -> Predicate {
    proof_decl! {
        let ghost given = tests@;
        let ghost steps = pipeline.steps@;
    }
    let mut tests = tests;
    let r = match tests.len() {
        0 => Predicate::literal(Truth::True),
        1 => tests.swap_remove(0),
        _ => Predicate::all(tests),
    };
    proof! {
        assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies
            true_when(w, r, s, pipeline_holds(q, pipeline, depth)) by {
            let hold = lemma_each_true(place, given, pipeline, depth, q, w, s);
            if steps.len() == 0 {
                lemma_literal_tells(w, opentide_semantics::truth::Truth::True, s);
            } else if steps.len() == 1 {
                assert(r == given[0]);
            } else {
                lemma_connected(w, r, given, true, s, hold);
            }
        }
    }
    r
}

verus! {

/// Whether it is of a stage, wherever the row is seen.
spec fn step_is_said(of: Place, step: Step, depth: nat) -> bool {
    forall|q: Asked, w: World, s: Scope| #[trigger] of.sees(q, w, s) ==> step_said(q, step, depth)
}

/// Whether a test tells whether an event passes a stage, and the stage is of the meaning.
#[verifier::opaque]
spec fn tells_step(of: Place, test: Predicate, step: Step, depth: nat) -> bool {
    &&& tells_of(of, test, |q: Asked| step_holds(q, step, depth))
    &&& step_is_said(of, step, depth)
}

/// Whether each of these tests is that of a stage, in their order.
spec fn each_tells(of: Place, tests: Seq<Predicate>, steps: Seq<Step>, depth: nat) -> bool {
    &&& tests.len() <= steps.len()
    &&& forall|j: int| 0 <= j < tests.len() ==> tells_step(of, #[trigger] tests[j], steps[j], depth)
}

/// The test that `step_passes` gives is one that tells of the stage.
proof fn lemma_tells_step(of: Place, test: Predicate, step: Step, depth: nat)
    requires
        tells_of(of, test, |q: Asked| step_holds(q, step, depth)),
        step_is_said(of, step, depth),
    ensures
        tells_step(of, test, step, depth),
{
    reveal(tells_step);
}

/// What each stage says of a row, which its test tells, and which all hold where the
/// pipeline does.
proof fn lemma_each_true(
    of: Place,
    tests: Seq<Predicate>,
    pipeline: Pipeline,
    depth: nat,
    q: Asked,
    w: World,
    s: Scope,
) -> (hold: Seq<bool>)
    requires
        each_tells(of, tests, pipeline.steps@, depth),
        tests.len() == pipeline.steps@.len(),
        of.sees(q, w, s),
    ensures
        hold.len() == tests.len(),
        forall|j: int| 0 <= j < tests.len() ==> true_when(w, #[trigger] tests[j], s, hold[j]),
        pipeline_holds(q, pipeline, depth) == (forall|j: int|
            0 <= j < hold.len() ==> #[trigger] hold[j]),
{
    let steps = pipeline.steps@;
    let hold = Seq::new(steps.len(), |j: int| step_holds(q, steps[j], depth));
    assert forall|j: int| 0 <= j < steps.len() implies true_when(
        w,
        #[trigger] tests[j],
        s,
        hold[j],
    ) by {
        lemma_true_of_step(of, tests[j], steps[j], depth, q, w, s);
    }
    lemma_steps(q, pipeline, depth, hold);
    hold
}

/// Such a test is true of a row that the stage holds of, and of no other.
proof fn lemma_true_of_step(
    of: Place,
    test: Predicate,
    step: Step,
    depth: nat,
    q: Asked,
    w: World,
    s: Scope,
)
    requires
        tells_step(of, test, step, depth),
        of.sees(q, w, s),
    ensures
        true_when(w, test, s, step_holds(q, step, depth)),
        step_said(q, step, depth),
{
    reveal(tells_step);
}

/// Nothing is said of a pipeline with a stage of which nothing is said.
proof fn lemma_one_left(of: Place, steps: Seq<Step>, i: int, depth: nat)
    requires
        0 <= i < steps.len(),
        step_left(of, steps[i], depth),
    ensures
        nowhere(of, |q: Asked| all_said(q, steps, depth)),
{
    let said = |q: Asked| all_said(q, steps, depth);
    assert forall|q: Asked| q.cols == of.cols implies !(#[trigger] said(q)) by {
        reveal(step_left);
        assert(!step_said(q, steps[i], depth));
    }
}

/// A pipeline is of the meaning where each stage is.
proof fn lemma_each_said(of: Place, tests: Seq<Predicate>, steps: Seq<Step>, depth: nat)
    requires
        each_tells(of, tests, steps, depth),
        tests.len() == steps.len(),
    ensures
        wherever(of, |q: Asked| all_said(q, steps, depth)),
{
    let said = |q: Asked| all_said(q, steps, depth);
    assert forall|q: Asked, w: World, s: Scope| #[trigger] of.sees(q, w, s) implies said(q) by {
        assert forall|j: int| 0 <= j < steps.len() implies step_said(
            q,
            #[trigger] steps[j],
            depth,
        ) by {
            assert(tells_step(of, tests[j], steps[j], depth));
            lemma_true_of_step(of, tests[j], steps[j], depth, q, w, s);
        }
    }
}

/// `!f()` holds where `f()` does not, but for a `regex()` that keeps every event.
proof fn lemma_turns(call: Call, depth: nat)
    requires
        call.name@ == "regex"@ ==> forall|q: Asked| #[trigger]
            meaning::flag(q, args_of(call), "strict"@, true) == Some(true),
    ensures
        forall|q: Asked| #[trigger]
            says_call(call, true, depth)(q) == !says_call(call, false, depth)(q),
{
    assert forall|q: Asked| #[trigger]
        says_call(call, true, depth)(q) == !says_call(call, false, depth)(q) by {
        let args = args_of(call);
        assert(call.name@ == "regex"@ ==> meaning::flag(q, args, "strict"@, true) == Some(true));
        assert(meaning::said(q, call.name@, args, true, call.at, depth) == meaning::said(
            q,
            call.name@,
            args,
            false,
            call.at,
            depth,
        ));
    }
}

/// A pipeline of filters holds where each of its stages does.
proof fn lemma_steps(q: Asked, pipeline: Pipeline, depth: nat, hold: Seq<bool>)
    requires
        hold == Seq::new(pipeline.steps@.len(), |j: int| step_holds(q, pipeline.steps@[j], depth)),
    ensures
        pipeline_holds(q, pipeline, depth) == (forall|j: int|
            0 <= j < hold.len() ==> #[trigger] hold[j]),
{
    if forall|j: int| 0 <= j < hold.len() ==> #[trigger] hold[j] {
        assert forall|j: int| 0 <= j < pipeline.steps@.len() implies step_holds(
            q,
            #[trigger] pipeline.steps@[j],
            depth,
        ) by {
            assert(hold[j]);
        }
    }
    if pipeline_holds(q, pipeline, depth) {
        assert forall|j: int| 0 <= j < hold.len() implies #[trigger] hold[j] by {
            assert(step_holds(q, pipeline.steps@[j], depth));
        }
    }
}

} // verus!
