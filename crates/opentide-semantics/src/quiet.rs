//! Tests that can be asked anywhere: they give the same truth value in every place
//! of a module, and never stop a row or a run. So a filter can be taken apart into
//! two, each with some of its tests, and keeps the same rows.

use vstd::prelude::*;

use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::formed::{admits, must_agree};
#[cfg(verus_keep_ghost)]
use crate::function::{call, function};
#[cfg(verus_keep_ghost)]
use crate::keys::Says;
#[cfg(verus_keep_ghost)]
use crate::lineage::{call_same, each_same};
use crate::meaning::World;
#[cfg(verus_keep_ghost)]
use crate::meaning::*;
use crate::module::*;
#[cfg(verus_keep_ghost)]
use crate::near::*;
#[cfg(verus_keep_ghost)]
use crate::part::*;
use crate::part::{Part, Way};
use crate::truth::Truth;
use crate::value::*;
use crate::words::*;

verus! {

/// Whether a function never fails the run.
pub open spec fn never_fails(f: Function) -> bool {
    match f {
        Function::Cast { on_fail, .. }
        | Function::ParseTime { on_fail, .. }
        | Function::ParseJson { on_fail }
        | Function::Base64Decode { on_fail, .. }
        | Function::HexDecode { on_fail, .. } => on_fail == Choice::Set(OnFail::Missing),
        Function::UrlDecode { on_fail, .. } => on_fail matches Choice::Set(how) && how
            != OnUrlFail::Error,
        _ => true,
    }
}

/// Whether a part, those in it aside, gives the same wherever it stands and stops
/// nothing. A plan does not: which of its rows comes first is the engine's to say.
/// Nor does a box whose answer is not of its arguments alone, or that may fail in
/// another way than to give nothing.
pub open spec fn quiet_itself(of: Part) -> bool {
    match of {
        Part::Predicate(_) => true,
        Part::Term(Term::Scalar(..)) => false,
        Part::Term(Term::Call(f, ..)) => never_fails(f),
        Part::Term(Term::Opaque(ask)) => ask.reads is Args && ask.repeats is Always
            && ask.on_failure == Some(OnFailure::Missing),
        Part::Term(_) => true,
        _ => false,
    }
}

/// Whether that is so of a part and of every part in it.
#[verifier::opaque]
pub open spec fn quiet(of: Part) -> bool {
    forall|way: Way| #[trigger] part_at(of, way) is Some ==> quiet_itself(part_at(of, way)->0)
}

/// The same of some parts.
pub open spec fn all_quiet(of: Parts) -> bool {
    forall|i: int| 0 <= i < of.len() ==> quiet(#[trigger] of[i].0)
}

/// Whether the same can be read in two places.
pub open spec fn reads_alike(a: Scope, b: Scope) -> bool {
    a.row == b.row && a.of == b.of && a.params == b.params && a.elements == b.elements
}

/// Whether a plan is a chain of filters over what is read, each with a quiet
/// predicate: then their tests can be parted and put in another order.
pub open spec fn comes_apart(p: Plan) -> bool
    decreases p,
{
    match p {
        Plan::Source { window, .. } => !(window is Between),
        Plan::Reference { .. } => true,
        Plan::Filter { input, condition } => quiet(Part::Predicate(condition)) && comes_apart(
            *input,
        ),
        _ => false,
    }
}

/// The parts of a quiet part are.
pub proof fn lemma_quiet_parts(of: Part)
    requires
        quiet(of),
    ensures
        quiet_itself(of),
        all_quiet(parts(of)),
{
    reveal(quiet);
    assert(part_at(of, Seq::empty()) == Some(of));
    assert forall|i: int| 0 <= i < parts(of).len() implies quiet(#[trigger] parts(of)[i].0) by {
        assert forall|way: Way| #[trigger]
            part_at(parts(of)[i].0, way) is Some implies quiet_itself(
            part_at(parts(of)[i].0, way)->0,
        ) by {
            let on = seq![i as nat] + way;
            assert(on.skip(1) =~= way);
            assert(part_at(of, on) == part_at(parts(of)[i].0, way));
        }
    }
}

/// So are those of each list of a flat one.
proof fn lemma_quiet_flat(of: Seq<Parts>, i: int)
    requires
        all_quiet(of.flatten()),
        0 <= i < of.len(),
    ensures
        all_quiet(of[i]),
    decreases of.len(),
{
    broadcast use vstd::seq_lib::group_seq_properties;

    let rest = of.drop_first();
    assert(of.flatten() == of.first() + rest.flatten());
    if i == 0 {
        assert forall|k: int| 0 <= k < of[0].len() implies quiet(#[trigger] of[0][k].0) by {
            assert(of.flatten()[k] == of[0][k]);
        }
    } else {
        assert forall|k: int| 0 <= k < rest.flatten().len() implies quiet(
            #[trigger] rest.flatten()[k].0,
        ) by {
            assert(of.flatten()[of[0].len() + k] == rest.flatten()[k]);
        }
        lemma_quiet_flat(rest, i - 1);
        assert(rest[i - 1] == of[i]);
    }
}

/// Values that are all there are there together.
broadcast proof fn each_is_ok<T>(n: nat, f: spec_fn(int) -> Fate<T>)
    requires
        forall|i: int| 0 <= i < n ==> (#[trigger] f(i)) is Ok,
    ensures
        (#[trigger] each(n, f)) is Ok,
    decreases n,
{
    if n > 0 {
        each_is_ok((n - 1) as nat, f);
    }
}

/// A function that never fails has a value.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_function_is_ok(
    e: Env,
    f: Function,
    args: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        never_fails(f),
        forall|i: int, v: Value| (#[trigger] inner(i, v)) is Ok,
    ensures
        function(e, f, args, inner) is Ok,
{
    reveal(function);
    broadcast use each_is_ok;

}

/// And so has a call of one.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_call_is_ok(
    e: Env,
    f: Function,
    args: Seq<Value>,
    each_element: bool,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        never_fails(f),
        forall|i: int, v: Value| (#[trigger] inner(i, v)) is Ok,
    ensures
        call(e, f, args, each_element, inner) is Ok,
{
    reveal(call);
    broadcast use each_is_ok;

    assert forall|args: Seq<Value>| (#[trigger] function(e, f, args, inner)) is Ok by {
        lemma_function_is_ok(e, f, args, inner);
    }
}

/// A call has a value where its arguments have one, and what it asks of an element.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_call_is_there(w: World, f: Function, of: Seq<Term>, each_element: bool, at: Scope)
    requires
        never_fails(f),
        forall|i: int| 0 <= i < of.len() ==> term(w, #[trigger] of[i], at.part(i as nat)) is Ok,
        forall|i: int, y: Value|
            #![trigger at.part(of.len()).element(i as nat, f->ListMap_name, y)]
            f matches Function::ListMap { name, make } ==> term(
                w,
                *make,
                at.part(of.len()).element(i as nat, name, y),
            ) is Ok,
        forall|i: int, y: Value|
            #![trigger at.part(of.len()).element(i as nat, f->ListFilter_name, y)]
            f matches Function::ListFilter { name, condition } ==> pred(
                w,
                *condition,
                at.part(of.len()).element(i as nat, name, y),
            ) is Ok,
        f matches Function::Bin { origin: Some(origin), .. } ==> term(
            w,
            *origin,
            at.part(of.len()),
        ) is Ok,
    ensures
        term(w, Term::Call(f, of, each_element), at) is Ok,
{
    let own = at.part(of.len());
    let values = each(
        of.len(),
        |i: int|
            if 0 <= i < of.len() {
                term(w, of[i], at.part(i as nat))
            } else {
                Ok(Value::Missing)
            },
    );
    let inner = |i: int, v: Value|
        match f {
            Function::ListMap { name, make } => term(w, *make, own.element(i as nat, name, v)),
            Function::ListFilter { name, condition } => match pred(
                w,
                *condition,
                own.element(i as nat, name, v),
            ) {
                Ok(t) => Ok(Value::Bool(t is True)),
                Err(stop) => Err(stop),
            },
            Function::Bin { origin: Some(origin), .. } => term(w, *origin, own),
            _ => Ok(Value::Missing),
        };
    assert(values is Ok) by {
        broadcast use each_is_ok;

    }
    assert forall|i: int, v: Value| (#[trigger] inner(i, v)) is Ok by {}
    lemma_call_is_ok(w.env, f, values->Ok_0, each_element, inner);
    assert(term(w, Term::Call(f, of, each_element), at) == call(
        w.env,
        f,
        values->Ok_0,
        each_element,
        inner,
    )) by {
        reveal(term);
        reveal(pred);
        broadcast use {each_same, call_same};

    }
}

/// What is said of each element of a list is there when it is of each.
broadcast proof fn elements_are_ok(x: Fate<Value>, name: Text, p: Says, at: Scope)
    requires
        x is Ok,
        forall|n: nat, y: Value| p(#[trigger] at.part(1).element(n, name, y)) is Ok,
    ensures
        #[trigger] over_elements(x, name, p, at) is Ok,
{
    reveal(over_elements);
    if let Ok(found) = x {
        let all = |i: int| p(at.part(1).element(i as nat, name, listed(found)[i]));
        each_is_ok(listed(found).len(), all);
    }
}

/// Whether a predicate is there for every element.
spec fn there_for_each(w: World, name: Text, p: Predicate, at: Scope) -> bool {
    forall|n: nat, y: Value| pred(w, p, #[trigger] at.part(1).element(n, name, y)) is Ok
}

/// A predicate of the elements of a list is there where that is.
#[verifier::spinoff_prover]
proof fn lemma_elements_are_there(
    w: World,
    p: Predicate,
    x: Term,
    name: Text,
    q: Predicate,
    at: Scope,
)
    requires
        p == Predicate::Some(x, name, Box::new(q)) || p == Predicate::Every(x, name, Box::new(q)),
        term(w, x, at.part(0)) is Ok,
        there_for_each(w, name, q, at),
    ensures
        pred(w, p, at) is Ok,
{
    elements_are_ok(term(w, x, at.part(0)), name, |at: Scope| pred(w, q, at), at);
    reveal(pred);
    reveal(term);
    broadcast use elements_are_ok;

}

/// Any other is there where what it is made of is.
#[verifier::spinoff_prover]
proof fn lemma_predicate_is_there(w: World, p: Predicate, at: Scope)
    requires
        match p {
            Predicate::All(of) | Predicate::Any(of) => preds(w, of, at) is Ok,
            Predicate::Not(q) | Predicate::Settle(q) => pred(w, *q, at) is Ok,
            Predicate::Lit(_) => true,
            Predicate::Present(x, _) | Predicate::Truth(x) => term(w, x, at) is Ok,
            Predicate::Test(t) => term(w, t.test, at.part(0)) is Ok && terms(
                w,
                t.values,
                at.part(1),
            ) is Ok,
            Predicate::Open(open) => match open.candidates {
                Some(of) => {
                    let nth = candidate(w.env, open);
                    0 <= nth < of.len() ==> pred(w, of[nth], at) is Ok
                },
                None => true,
            },
            _ => false,
        },
    ensures
        pred(w, p, at) is Ok,
{
    hide(candidate);
    reveal(pred);
    reveal(preds);
    reveal(term);
    reveal(terms);
}

/// A quiet term gives the same in two places where the same can be read, and has a
/// value there.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn theorem_quiet_term(w: World, x: Term, a: Scope, b: Scope)
    requires
        admits(w.module, w.env),
        quiet(Part::Term(x)),
        reads_alike(a, b),
    ensures
        term(w, x, a) == term(w, x, b),
        term(w, x, a) is Ok,
    decreases x, 1nat,
{
    hide(admits);
    reveal(term);
    let of = Part::Term(x);
    lemma_quiet_parts(of);
    match x {
        Term::Call(f, args, each_element) => {
            lemma_quiet_call(w, f, args, each_element, a, b);
        },
        Term::Choose(cases, otherwise) => {
            let its = each_case(cases).flatten();
            assert forall|i: int| 0 <= i < its.len() implies quiet(#[trigger] its[i].0) by {
                assert(parts(of)[i] == its[i]);
            }
            lemma_quiet_case(w, cases, a, b, 0);
            if let Some(x) = otherwise {
                assert(parts(of)[its.len() as int].0 == Part::Term(*x));
                theorem_quiet_term(w, *x, a.part(cases.len()), b.part(cases.len()));
            }
        },
        Term::Bool(p) => {
            assert(parts(of)[0].0 == Part::Predicate(*p));
            theorem_quiet(w, *p, a, b);
        },
        Term::Opaque(ask) => {
            lemma_quiet_box(w, ask, a, b);
        },
        Term::Open(open) => {
            if let Some(all) = open.candidates {
                let nth = candidate(w.env, open);
                if 0 <= nth < all.len() {
                    assert(parts(of)[nth].0 == Part::Term(all[nth]));
                    theorem_quiet_term(w, all[nth], a, b);
                }
            }
        },
        _ => {},
    }
}

/// What a quiet box answers: an environment has to answer it by its arguments.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_quiet_box(w: World, ask: Opaque, a: Scope, b: Scope)
    requires
        admits(w.module, w.env),
        quiet(Part::Term(Term::Opaque(ask))),
        reads_alike(a, b),
    ensures
        term(w, Term::Opaque(ask), a) == term(w, Term::Opaque(ask), b),
        term(w, Term::Opaque(ask), a) is Ok,
    decreases Term::Opaque(ask), 0nat,
{
    let x = Term::Opaque(ask);
    assert(x->Opaque_0 == ask);
    let of = Part::Term(x);
    lemma_quiet_parts(of);
    let its = each_argument(ask.args).flatten();
    assert forall|i: int| 0 <= i < its.len() implies quiet(#[trigger] its[i].0) by {
        assert(parts(of)[i] == its[i]);
    }
    assert forall|i: int| 0 <= i < ask.args.len() implies ((
    #[trigger] ask.args[i]) matches Argument::Term(_, x) ==> term(w, x, a.part(i as nat)) == term(
        w,
        x,
        b.part(i as nat),
    ) && term(w, x, a.part(i as nat)) is Ok) by {
        if let Argument::Term(_, x) = ask.args[i] {
            lemma_quiet_flat(each_argument(ask.args), i);
            assert(each_argument(ask.args)[i][0].0 == Part::Term(x));
            theorem_quiet_term(w, x, a.part(i as nat), b.part(i as nat));
        }
    }
    lemma_arguments_by(w, w, ask.args, a, b);
    assert(arguments(w, ask.args, a) is Ok) by {
        reveal(arguments);
        reveal(term);
        broadcast use each_is_ok;

    }
    reveal(term);
    reveal(arguments);
    reveal(reply);
    let args = arguments(w, ask.args, a)->Ok_0;
    let one = Ask { call: ask, args, inputs: Seq::empty(), site: a.site };
    let two = Ask { call: ask, args, inputs: Seq::empty(), site: b.site };
    assert(must_agree(one, two));
    assert((w.env.boxes)(one) == (w.env.boxes)(two));
}

/// A call of a function that never fails.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_quiet_call(
    w: World,
    f: Function,
    args: Seq<Term>,
    each_element: bool,
    a: Scope,
    b: Scope,
)
    requires
        admits(w.module, w.env),
        quiet(Part::Term(Term::Call(f, args, each_element))),
        reads_alike(a, b),
    ensures
        term(w, Term::Call(f, args, each_element), a) == term(
            w,
            Term::Call(f, args, each_element),
            b,
        ),
        term(w, Term::Call(f, args, each_element), a) is Ok,
    decreases Term::Call(f, args, each_element), 0nat,
{
    hide(admits);
    let x = Term::Call(f, args, each_element);
    assert(x->Call_0 == f && x->Call_1 == args);
    lemma_quiet_parts(Part::Term(x));
    let its = some_terms(args) + function_parts(f);
    assert(parts(Part::Term(x)) == its);
    assert forall|i: int| 0 <= i < args.len() implies term(w, #[trigger] args[i], a.part(i as nat))
        == term(w, args[i], b.part(i as nat)) && term(w, args[i], a.part(i as nat)) is Ok by {
        assert(its[i].0 == Part::Term(args[i]));
        theorem_quiet_term(w, args[i], a.part(i as nat), b.part(i as nat));
    }
    let own = a.part(args.len());
    let other = b.part(args.len());
    assert(function_parts(f).len() > 0 ==> quiet(function_parts(f)[0].0)) by {
        if function_parts(f).len() > 0 {
            assert(its[args.len() as int] == function_parts(f)[0]);
        }
    }
    match f {
        Function::ListMap { name, make } => {
            assert(function_parts(f)[0].0 == Part::Term(*make));
            assert forall|i: int, y: Value| #[trigger]
                term(w, *make, own.element(i as nat, name, y)) == term(
                    w,
                    *make,
                    other.element(i as nat, name, y),
                ) && term(w, *make, own.element(i as nat, name, y)) is Ok by {
                theorem_quiet_term(
                    w,
                    *make,
                    own.element(i as nat, name, y),
                    other.element(i as nat, name, y),
                );
            }
        },
        Function::ListFilter { name, condition } => {
            assert(function_parts(f)[0].0 == Part::Predicate(*condition));
            assert forall|i: int, y: Value| #[trigger]
                pred(w, *condition, own.element(i as nat, name, y)) == pred(
                    w,
                    *condition,
                    other.element(i as nat, name, y),
                ) && pred(w, *condition, own.element(i as nat, name, y)) is Ok by {
                theorem_quiet(
                    w,
                    *condition,
                    own.element(i as nat, name, y),
                    other.element(i as nat, name, y),
                );
            }
        },
        Function::Bin { origin: Some(origin), .. } => {
            assert(function_parts(f)[0].0 == Part::Term(*origin));
            theorem_quiet_term(w, *origin, own, other);
        },
        _ => {},
    }
    lemma_call_by(w, w, f, args, each_element, a, b);
    lemma_call_is_there(w, f, args, each_element, a);
}

/// The first case that holds.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn lemma_quiet_case(w: World, cases: Seq<(Predicate, Term)>, a: Scope, b: Scope, i: nat)
    requires
        admits(w.module, w.env),
        all_quiet(each_case(cases).flatten()),
        reads_alike(a, b),
    ensures
        first_case(w, cases, a, i) == first_case(w, cases, b, i),
        first_case(w, cases, a, i) is Ok,
    decreases cases, cases.len() - i,
{
    hide(admits);
    reveal(first_case);
    if i < cases.len() {
        let c = cases[i as int];
        lemma_quiet_flat(each_case(cases), i as int);
        let its = each_case(cases)[i as int];
        assert(its[0].0 == Part::Predicate(c.0));
        assert(its[1].0 == Part::Term(c.1));
        theorem_quiet(w, c.0, a.part(i), b.part(i));
        theorem_quiet_term(w, c.1, a.part(i), b.part(i));
        lemma_quiet_case(w, cases, a, b, i + 1);
    }
}

/// Some predicates.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn lemma_quiet_preds(w: World, of: Seq<Predicate>, a: Scope, b: Scope)
    requires
        admits(w.module, w.env),
        all_quiet(some_predicates(of)),
        reads_alike(a, b),
    ensures
        preds(w, of, a) == preds(w, of, b),
        preds(w, of, a) is Ok,
    decreases of, 0nat,
{
    hide(admits);
    assert forall|i: int| 0 <= i < of.len() implies pred(w, #[trigger] of[i], a.part(i as nat))
        == pred(w, of[i], b.part(i as nat)) && pred(w, of[i], a.part(i as nat)) is Ok by {
        assert(some_predicates(of)[i].0 == Part::Predicate(of[i]));
        theorem_quiet(w, of[i], a.part(i as nat), b.part(i as nat));
    }
    lemma_preds_by(w, w, of, a, b);
    reveal(preds);
    broadcast use each_is_ok;

}

/// A quiet predicate gives the same in two places where the same can be read, and
/// has a truth value there.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn theorem_quiet(w: World, p: Predicate, a: Scope, b: Scope)
    requires
        admits(w.module, w.env),
        quiet(Part::Predicate(p)),
        reads_alike(a, b),
    ensures
        pred(w, p, a) == pred(w, p, b),
        pred(w, p, a) is Ok,
    decreases p, 1nat,
{
    hide(admits);
    let of = Part::Predicate(p);
    lemma_quiet_parts(of);
    match p {
        Predicate::All(all) | Predicate::Any(all) => {
            lemma_quiet_preds(w, all, a, b);
            lemma_pred_many(w, w, p, a, b);
        },
        Predicate::Not(q) | Predicate::Settle(q) => {
            assert(parts(of)[0].0 == Part::Predicate(*q));
            theorem_quiet(w, *q, a, b);
            lemma_pred_one(w, w, p, a, b);
        },
        Predicate::Present(x, _) | Predicate::Truth(x) => {
            assert(parts(of)[0].0 == Part::Term(x));
            theorem_quiet_term(w, x, a, b);
            lemma_pred_terms(w, w, p, a, b);
        },
        Predicate::Some(x, name, q) | Predicate::Every(x, name, q) => {
            assert(parts(of)[0].0 == Part::Term(x));
            assert(parts(of)[1].0 == Part::Predicate(*q));
            theorem_quiet_term(w, x, a.part(0), b.part(0));
            assert forall|n: nat, y: Value|
                pred(w, *q, #[trigger] a.part(1).element(n, name, y)) == pred(
                    w,
                    *q,
                    b.part(1).element(n, name, y),
                ) && pred(w, *q, a.part(1).element(n, name, y)) is Ok by {
                theorem_quiet(w, *q, a.part(1).element(n, name, y), b.part(1).element(n, name, y));
            }
            lemma_pred_elements(w, w, p, a, b);
            assert(there_for_each(w, name, *q, a));
            lemma_elements_are_there(w, p, x, name, *q, a);
        },
        Predicate::Test(t) => {
            assert(parts(of)[0].0 == Part::Term(t.test));
            theorem_quiet_term(w, t.test, a.part(0), b.part(0));
            assert forall|i: int| 0 <= i < t.values.len() implies term(
                w,
                #[trigger] t.values[i],
                a.part(1).part(i as nat),
            ) == term(w, t.values[i], b.part(1).part(i as nat)) && term(
                w,
                t.values[i],
                a.part(1).part(i as nat),
            ) is Ok by {
                assert(parts(of)[i + 1].0 == Part::Term(t.values[i]));
                theorem_quiet_term(
                    w,
                    t.values[i],
                    a.part(1).part(i as nat),
                    b.part(1).part(i as nat),
                );
            }
            lemma_terms_by(w, w, t.values, a.part(1), b.part(1));
            assert(terms(w, t.values, a.part(1)) is Ok) by {
                reveal(terms);
                reveal(term);
                broadcast use each_is_ok;

            }
            lemma_pred_terms(w, w, p, a, b);
        },
        Predicate::Open(open) => {
            if let Some(all) = open.candidates {
                let nth = candidate(w.env, open);
                if 0 <= nth < all.len() {
                    assert(parts(of)[nth].0 == Part::Predicate(all[nth]));
                    theorem_quiet(w, all[nth], a, b);
                }
            }
            lemma_pred_one(w, w, p, a, b);
        },
        Predicate::Lit(_) => {
            lemma_pred_one(w, w, p, a, b);
        },
    }
    if !(p is Some || p is Every) {
        lemma_predicate_is_there(w, p, a);
    }
}

} // verus!
