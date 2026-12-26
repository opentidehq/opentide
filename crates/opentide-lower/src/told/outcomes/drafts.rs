//! What the drafts of [`crate::form`] come to: one lemma for each constructor,
//! which asks what the constructor ensures and what each part comes to, and a
//! row of a profile over what its arguments come to.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, pred, term, visible};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::test;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Elements, Quantor};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{
    Comes, argument_comes, called, chosen, comes, compared, found, just, lemma_bool_comes,
    lemma_box_term_comes, lemma_call_comes, lemma_choose_comes, lemma_gives_comes,
    lemma_open_term_comes, lemma_plain_comes, lemma_present_may, lemma_tried_comes,
    lemma_truth_of_comes, lemma_unlisted_term_comes, lemma_wider_worth, no_own, of_each,
    plain_value, told_truth, told_value, tried, unsaid, worth_any,
};
#[cfg(verus_keep_ghost)]
use crate::fill::{Absent, Given, Template, row_gives};
#[cfg(verus_keep_ghost)]
use crate::form::{Argument, Boxed, Constant, Op, Predicate, Term, Unknown, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::dressed;
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, box_says, case_says, cases_say, compares, constant_says, each, lemma_dressed_term,
    lemma_usual, op_says, plainly, says, says_term, term_opens,
};
#[cfg(verus_keep_ghost)]
use crate::told::exact::{May, comes_to, lemma_wider, may_be};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, lemma_constant_worth, plain, second, value_in, worth};

verus! {

/// Where a draft is, and how it was written, changes nothing of what it may
/// come to.
pub proof fn lemma_dressed_worth(w: World, of: Term, from: Term, at: Scope, may: Comes)
    requires
        dressed(of.formal(), from.formal()),
        worth_any(w, from, at, may),
    ensures
        worth_any(w, of, at, may),
{
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies comes(
        w,
        x,
        at,
        may,
    ) by {
        lemma_dressed_term(of.formal(), from.formal(), x);
    }
}

/// What a draft may come to among less, it may among more.
pub proof fn lemma_wider_worth_any(w: World, of: Term, at: Scope, may: Comes, more: Comes)
    requires
        worth_any(w, of, at, may),
        forall|f: Fate<Value>| #[trigger] may(f) ==> more(f),
    ensures
        worth_any(w, of, at, more),
{
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies comes(
        w,
        x,
        at,
        more,
    ) by {
        lemma_wider_worth(w, x, at, may, more);
    }
}

/// The same for a predicate.
pub proof fn lemma_wider_may_be(w: World, of: Predicate, at: Scope, may: May, more: May)
    requires
        may_be(w, of, at, may),
        forall|f: Fate<Truth>| #[trigger] may(f) ==> more(f),
    ensures
        may_be(w, of, at, more),
{
    assert forall|p: means::Predicate| #[trigger] says(of.formal(), p) implies comes_to(
        w,
        p,
        at,
        more,
    ) by {
        lemma_wider(w, p, at, may, more);
    }
}

/// `worth` says that this value is the one outcome.
pub proof fn lemma_worth_just(w: World, of: Term, at: Scope, v: Value)
    ensures
        worth(w, of, at, v) <==> worth_any(w, of, at, just(v)),
{
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies (crate::told::gives(
        w,
        x,
        at,
        v,
    ) <==> comes(w, x, at, just(v))) by {
        lemma_gives_comes(w, x, at, v);
    }
}

/// A column, a text, a run's time, a parameter, an element and the row: each
/// comes to the value that stands beside it.
pub proof fn lemma_plain_worth_any(w: World, of: Term, x: means::Term, at: Scope)
    requires
        forall|y: means::Term| #[trigger] says_term(of.formal(), y) ==> y == x,
        plain_value(w, x, at) is Some,
    ensures
        worth_any(w, of, at, just(plain_value(w, x, at)->0)),
{
    assert forall|y: means::Term| #[trigger] says_term(of.formal(), y) implies comes(
        w,
        y,
        at,
        just(plain_value(w, x, at)->0),
    ) by {
        lemma_plain_comes(w, x, at);
    }
}

/// `Term::constant` comes to its value.
pub proof fn lemma_constant_worth_any(w: World, of: Constant, term: Term, at: Scope)
    requires
        value_in(of) is Some,
        forall|x: means::Term| #[trigger]
            says_term(term.formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
                of.says(),
                v,
            )),
    ensures
        worth_any(w, term, at, just(value_in(of)->0)),
{
    lemma_constant_worth(w, of, term, at);
    lemma_worth_just(w, term, at, value_in(of)->0);
}

/// `Term::call`, with options or without: the function that it is read as makes
/// its outcomes of those of the arguments.
pub proof fn lemma_call_worth_any(
    w: World,
    of: Term,
    f: means::Function,
    each_element: bool,
    args: Seq<Term>,
    at: Scope,
    may: Seq<Comes>,
)
    requires
        no_own(f),
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> (x matches means::Term::Call(g, xs, lists) && g == f
                && lists == each_element && crate::made::terms_say(each(args), xs)),
        args.len() == may.len(),
        forall|i: int| 0 <= i < args.len() ==> worth_any(w, #[trigger] args[i], at, may[i]),
    ensures
        worth_any(w, of, at, of_each(may, called(w.env, f, each_element))),
{
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies comes(
        w,
        x,
        at,
        of_each(may, called(w.env, f, each_element)),
    ) by {
        let xs = x->Call_1;
        let written = each(args)->List_0;
        assert forall|i: int| 0 <= i < xs.len() implies comes(w, #[trigger] xs[i], at, may[i]) by {
            assert(written[i] == args[i].formal());
            assert(says_term(written[i], xs[i]));
            assert(worth_any(w, args[i], at, may[i]));
        }
        lemma_call_comes(w, f, xs, each_element, at, may);
    }
}

/// `Term::choose` comes to what its cases choose.
pub proof fn lemma_choose_worth_any(
    w: World,
    of: Term,
    cases: Seq<(Predicate, Term)>,
    otherwise: Option<Term>,
    at: Scope,
    may: Seq<(May, Comes)>,
    other: Option<Comes>,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> (x matches means::Term::Choose(ps, o) && cases_say(
                cases,
                ps,
            ) && match (otherwise, o) {
                (Some(t), Some(y)) => says_term(t.formal(), *y),
                (None, None) => true,
                _ => false,
            }),
        cases.len() == may.len(),
        forall|i: int|
            0 <= i < cases.len() ==> may_be(w, (#[trigger] cases[i]).0, at, may[i].0) && worth_any(
                w,
                cases[i].1,
                at,
                may[i].1,
            ),
        match (otherwise, other) {
            (Some(t), Some(c)) => worth_any(w, t, at, c),
            (None, None) => true,
            _ => false,
        },
    ensures
        worth_any(w, of, at, chosen(may, other)),
{
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies comes(
        w,
        x,
        at,
        chosen(may, other),
    ) by {
        let ps = x->Choose_0;
        let o = x->Choose_1;
        assert forall|k: int| 0 <= k < ps.len() implies comes_to(
            w,
            (#[trigger] ps[k]).0,
            at,
            may[k].0,
        ) && comes(w, ps[k].1, at, may[k].1) by {
            assert(says(cases[k].0.formal(), ps[k].0));
            assert(says_term(cases[k].1.formal(), ps[k].1));
            assert(may_be(w, cases[k].0, at, may[k].0));
        }
        lemma_choose_comes(w, ps, o, at, may, other);
    }
}

/// `Term::bool` comes to the values of what its predicate comes to.
pub proof fn lemma_bool_worth_any(w: World, of: Term, p: Predicate, at: Scope, may: May)
    requires
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> (x matches means::Term::Bool(q) && says(p.formal(), *q)),
        may_be(w, p, at, may),
    ensures
        worth_any(w, of, at, told_value(may)),
{
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies comes(
        w,
        x,
        at,
        told_value(may),
    ) by {
        lemma_bool_comes(w, *x->Bool_0, at, may);
    }
}

/// `Predicate::truth` comes to the truth values of what its term comes to.
pub proof fn lemma_truth_may_be(w: World, of: Predicate, x: Term, at: Scope, may: Comes)
    requires
        forall|p: means::Predicate| #[trigger]
            says(of.formal(), p) ==> (p matches means::Predicate::Truth(t) && says_term(
                x.formal(),
                t,
            )),
        worth_any(w, x, at, may),
    ensures
        may_be(w, of, at, told_truth(may)),
{
    assert forall|p: means::Predicate| #[trigger] says(of.formal(), p) implies comes_to(
        w,
        p,
        at,
        told_truth(may),
    ) by {
        lemma_truth_of_comes(w, p->Truth_0, at, may);
    }
}

/// `Term::open` comes to what the candidate that is taken comes to.
pub proof fn lemma_open_worth_any(
    w: World,
    of: Term,
    why: Unknown,
    one: Term,
    other: Term,
    at: Scope,
    first: Comes,
    next: Comes,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> (x matches means::Term::Open(o) && term_opens(
                o,
                why,
                one.formal(),
                other.formal(),
            )),
        worth_any(w, one, at, first),
        worth_any(w, other, at, next),
    ensures
        worth_any(
            w,
            of,
            at,
            if second(w.env, why.name()) {
                next
            } else {
                first
            },
        ),
{
    let out = if second(w.env, why.name()) {
        next
    } else {
        first
    };
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies comes(
        w,
        x,
        at,
        out,
    ) by {
        lemma_open_term_comes(w, x->Open_0, at, first, next);
    }
}

/// `Term::any` comes to the value that the environment gives for its name.
pub proof fn lemma_unlisted_worth_any(w: World, of: Term, why: Unknown, at: Scope)
    requires
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> (x matches means::Term::Open(o) && o.id == why.name()
                && o.candidates is None),
    ensures
        worth_any(w, of, at, just((w.env.opened)(why.name()).value)),
{
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies comes(
        w,
        x,
        at,
        just((w.env.opened)(why.name()).value),
    ) by {
        lemma_unlisted_term_comes(w, x->Open_0, at);
    }
}

/// What a box of this name, of which nothing is known, comes to over what its
/// arguments may be.
pub open spec fn unknown_box(e: Env, name: Text, args: Seq<Comes>) -> Comes {
    |f: Fate<Value>|
        exists|call: means::Opaque| #[trigger] unsaid(e, call, args)(f) && call.name == name
}

/// Whether an argument of a box may be this.
pub open spec fn argument_worth(w: World, of: Argument, at: Scope, may: Comes) -> bool {
    match of {
        Argument::Row => may(Ok(Value::Map(visible(at.row)))),
        Argument::Of(x) => plainly(x.formal()) && worth_any(w, x, at, may),
        Argument::Named(_, x) => plainly(x.formal()) && worth_any(w, x, at, may),
    }
}

/// `Term::boxed` comes to an answer that the environment has for a box of its
/// name.
pub proof fn lemma_boxed_worth_any(w: World, of: Term, boxed: Boxed, at: Scope, args: Seq<Comes>)
    requires
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> (x matches means::Term::Opaque(call) && box_says(
                boxed,
                call,
            )),
        boxed.args@.len() == args.len(),
        forall|i: int|
            0 <= i < args.len() ==> argument_worth(w, #[trigger] boxed.args@[i], at, args[i]),
    ensures
        worth_any(w, of, at, unknown_box(w.env, boxed.name@, args)),
{
    let out = unknown_box(w.env, boxed.name@, args);
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies comes(
        w,
        x,
        at,
        out,
    ) by {
        let call = x->Opaque_0;
        assert forall|i: int| 0 <= i < args.len() implies argument_comes(
            w,
            #[trigger] call.args[i],
            at,
            args[i],
        ) by {
            assert(argument_worth(w, boxed.args@[i], at, args[i]));
            assert(crate::made::argument_says(boxed.args@[i], call.args[i]));
        }
        lemma_box_term_comes(w, call, at, args);
        let said = unsaid(w.env, call, args);
        assert forall|f: Fate<Value>| #[trigger] said(f) implies out(f) by {
            assert(unsaid(w.env, call, args)(f) && call.name == boxed.name@);
        }
        lemma_wider_worth(w, x, at, said, out);
    }
}

/// `Predicate::present` comes to whether each outcome of its term is a value.
pub proof fn lemma_present_may_be(w: World, of: Predicate, x: Term, at: Scope, may: Comes)
    requires
        forall|p: means::Predicate| #[trigger]
            says(of.formal(), p) ==> (p matches means::Predicate::Present(t, empty) && says_term(
                x.formal(),
                t,
            ) && empty == means::Choice::Set(false)),
        worth_any(w, x, at, may),
    ensures
        may_be(w, of, at, found(may)),
{
    assert forall|p: means::Predicate| #[trigger] says(of.formal(), p) implies comes_to(
        w,
        p,
        at,
        found(may),
    ) by {
        lemma_present_may(w, p->Present_0, at, may);
    }
}

/// A test without its terms: its operator and its options.
pub open spec fn options(p: means::Test) -> means::Test {
    means::Test { test: means::Term::Now, values: Seq::empty(), ..p }
}

/// One comparison goes by the operator, the letter case and the conversion.
proof fn lemma_compare_decides(
    e: Env,
    tokenizers: Map<Text, Text>,
    p: means::Test,
    q: means::Test,
    a: Value,
    b: Value,
)
    requires
        p.op == q.op,
        p.case == q.case,
        p.convert == q.convert,
    ensures
        opentide_semantics::test::compare(e, tokenizers, p, a, b)
            == opentide_semantics::test::compare(e, tokenizers, q, a, b),
{
}

/// What a test comes to goes by its operator and its options.
pub proof fn lemma_options_decide(
    e: Env,
    tokenizers: Map<Text, Text>,
    p: means::Test,
    q: means::Test,
    v: Value,
    values: Seq<Value>,
)
    requires
        options(p) == options(q),
    ensures
        test(e, tokenizers, p, v, values) == test(e, tokenizers, q, v, values),
{
    hide(opentide_semantics::test::compare);
    hide(opentide_semantics::test::compared_with);
    hide(opentide_semantics::truth::any);
    hide(opentide_semantics::truth::all);
    // Each option is that of the test without its terms.
    let (a, b) = (options(p), options(q));
    assert(p.op == a.op && p.case == a.case && p.convert == a.convert && p.matches == a.matches);
    assert(p.elements == a.elements && p.negated == a.negated);
    assert(p.missing == a.missing && p.both_missing == a.both_missing);
    assert(q.op == b.op && q.case == b.case && q.convert == b.convert && q.matches == b.matches);
    assert(q.elements == b.elements && q.negated == b.negated);
    assert(q.missing == b.missing && q.both_missing == b.both_missing);
    reveal(test);
    let how = opentide_semantics::env::taken(e, p.elements);
    let against = opentide_semantics::test::compared_with(values, how);
    let by_p = |t: Value|
        {
            let each = against.map_values(
                |v: Value| opentide_semantics::test::compare(e, tokenizers, p, t, v),
            );
            if opentide_semantics::env::taken(e, p.matches) is Any {
                opentide_semantics::truth::any(each)
            } else {
                opentide_semantics::truth::all(each)
            }
        };
    let by_q = |t: Value|
        {
            let each = against.map_values(
                |v: Value| opentide_semantics::test::compare(e, tokenizers, q, t, v),
            );
            if opentide_semantics::env::taken(e, q.matches) is Any {
                opentide_semantics::truth::any(each)
            } else {
                opentide_semantics::truth::all(each)
            }
        };
    assert forall|t: Value| #[trigger] by_p(t) == by_q(t) by {
        let left = |v: Value| opentide_semantics::test::compare(e, tokenizers, p, t, v);
        let right = |v: Value| opentide_semantics::test::compare(e, tokenizers, q, t, v);
        assert forall|v: Value| #[trigger] left(v) == right(v) by {
            lemma_compare_decides(e, tokenizers, p, q, t, v);
        }
        assert(left =~= right);
    }
    assert(by_p =~= by_q);
}

/// Whether a predicate is read as a test of this term against these, with the
/// operator and the options of `shape`.
pub open spec fn reads_test(
    p: means::Predicate,
    of: Term,
    values: Seq<Term>,
    shape: means::Test,
) -> bool {
    &&& p matches means::Predicate::Test(t)
    &&& says_term(of.formal(), t.test)
    &&& t.values.len() == values.len()
    &&& forall|i: int|
        0 <= i < values.len() ==> says_term((#[trigger] values[i]).formal(), t.values[i])
    &&& options(t) == options(shape)
}

/// `Predicate::test`, with any options put into it, comes to what the
/// definition says of what its sides may be.
pub proof fn lemma_test_may_be(
    w: World,
    of: Predicate,
    x: Term,
    values: Seq<Term>,
    shape: means::Test,
    at: Scope,
    a: Comes,
    b: Seq<Comes>,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(of.formal(), p) ==> reads_test(p, x, values, shape),
        worth_any(w, x, at, a),
        values.len() == b.len(),
        forall|i: int| 0 <= i < values.len() ==> worth_any(w, #[trigger] values[i], at, b[i]),
    ensures
        may_be(w, of, at, tried(w.env, w.module.tokenizers, shape, a, b)),
{
    let tokenizers = w.module.tokenizers;
    let out = tried(w.env, tokenizers, shape, a, b);
    assert forall|p: means::Predicate| #[trigger] says(of.formal(), p) implies comes_to(
        w,
        p,
        at,
        out,
    ) by {
        assert(reads_test(p, x, values, shape));
        let t = p->Test_0;
        assert forall|i: int| 0 <= i < b.len() implies comes(
            w,
            #[trigger] t.values[i],
            at,
            b[i],
        ) by {
            assert(says_term(values[i].formal(), t.values[i]));
            assert(worth_any(w, values[i], at, b[i]));
        }
        lemma_tried_comes(w, t, at, a, b);
        let said = tried(w.env, tokenizers, t, a, b);
        assert forall|r: Fate<Truth>| #[trigger] said(r) implies out(r) by {
            let (f, fates) = choose|f: Fate<Value>, fates: Seq<Fate<Value>>|
                #![trigger a(f), super::drawn(b, fates)]
                a(f) && super::drawn(b, fates) && r == compared(
                    w.env,
                    tokenizers,
                    t,
                    f,
                    super::in_order(fates),
                );
            if let (Ok(v), Ok(of)) = (f, super::in_order(fates)) {
                lemma_options_decide(w.env, tokenizers, t, shape, v, of);
            }
            assert(a(f) && super::drawn(b, fates));
        }
        lemma_wider(w, p, at, said, out);
    }
}

/// The test that `Predicate::test` makes and nothing is put into: one of the
/// values, and one element of a list.
pub open spec fn usual_test(op: means::Op, case: Case, missing: Truth) -> means::Test {
    means::Test {
        missing: means::Choice::Set(missing),
        both_missing: means::Choice::Set(missing),
        ..plain(op, case)
    }
}

/// `Predicate::test` as it is made. `how` and `case` are what its operator is
/// read as (`op_says`, `case_says`).
pub proof fn lemma_usual_test_may_be(
    w: World,
    of: Predicate,
    x: Term,
    op: Op,
    values: Seq<Term>,
    missing: Truth,
    how: means::Op,
    case: Case,
    at: Scope,
    a: Comes,
    b: Seq<Comes>,
)
    requires
        compares(of.formal(), x.formal(), op, each(values), missing.formal()),
        op_says(op, how),
        case_says(op, means::Choice::Set(case)),
        worth_any(w, x, at, a),
        values.len() == b.len(),
        forall|i: int| 0 <= i < values.len() ==> worth_any(w, #[trigger] values[i], at, b[i]),
    ensures
        may_be(w, of, at, tried(w.env, w.module.tokenizers, usual_test(how, case, missing), a, b)),
{
    let shape = usual_test(how, case, missing);
    assert forall|p: means::Predicate| #[trigger] says(of.formal(), p) implies reads_test(
        p,
        x,
        values,
        shape,
    ) by {
        lemma_usual(of.formal(), x.formal(), op, each(values), missing.formal(), p);
        missing.lemma_reads();
        let t = p->Test_0;
        let written = each(values)->List_0;
        assert forall|i: int| 0 <= i < values.len() implies says_term(
            (#[trigger] values[i]).formal(),
            t.values[i],
        ) by {
            assert(written[i] == values[i].formal());
            assert(says_term(written[i], t.values[i]));
        }
        assert(t.op == how);
        assert(t.case == means::Choice::Set(case));
    }
    lemma_test_may_be(w, of, x, values, shape, at, a, b);
}

/// Whether these are arguments for a row that come to what they may: each term
/// to `args`, the predicate of each in `tests` to that, and the constant of each
/// in `written` is written so.
pub open spec fn given_for(
    w: World,
    given: Seq<Given>,
    at: Scope,
    args: Seq<Comes>,
    tests: Map<int, May>,
    written: Map<int, formal::Json>,
) -> bool {
    &&& given.len() == args.len()
    &&& forall|i: int|
        0 <= i < given.len() ==> worth_any(w, (#[trigger] given[i]).term, at, args[i])
    &&& forall|i: int| #[trigger]
        tests.contains_key(i) && 0 <= i < given.len() ==> (given[i].test matches Some(t) && may_be(
            w,
            t,
            at,
            tests[i],
        ))
    &&& forall|i: int| #[trigger]
        written.contains_key(i) && 0 <= i < given.len() ==> get(given[i].term.formal(), "const"@)
            == Some(written[i])
}

/// Whether a term read from a row filled with such arguments gives this at a
/// place.
pub open spec fn row_gave(
    w: World,
    template: Template,
    absent: Option<Absent>,
    args: Seq<Comes>,
    tests: Map<int, May>,
    written: Map<int, formal::Json>,
    at: Scope,
    given: Seq<Given>,
    j: formal::Json,
    x: means::Term,
    here: Scope,
    f: Fate<Value>,
) -> bool {
    &&& given_for(w, given, at, args, tests, written)
    &&& row_gives(template, absent, given, j)
    &&& says_term(j, x)
    &&& alike(here, at)
    &&& f == term(w, x, here)
}

/// What a row of a profile comes to over what its arguments may: whatever its
/// expression gives, filled with any arguments that come to these. A row is the
/// vendor's data, so this is what a call of it means.
///
/// `tests` has the predicate of each argument that the row reads as one, and
/// `written` the constant of each that it writes into an option (`bare`).
pub open spec fn row_comes(
    w: World,
    template: Template,
    absent: Option<Absent>,
    args: Seq<Comes>,
    tests: Map<int, May>,
    written: Map<int, formal::Json>,
    at: Scope,
) -> Comes {
    |f: Fate<Value>|
        exists|given: Seq<Given>, j: formal::Json, x: means::Term, here: Scope| #[trigger]
            row_gave(w, template, absent, args, tests, written, at, given, j, x, here, f)
}

/// A term that a row makes of its arguments comes to what the row does.
pub proof fn lemma_row_comes(
    w: World,
    of: Term,
    template: Template,
    absent: Option<Absent>,
    given: Seq<Given>,
    args: Seq<Comes>,
    tests: Map<int, May>,
    written: Map<int, formal::Json>,
    at: Scope,
)
    requires
        row_gives(template, absent, given, of.formal()),
        given_for(w, given, at, args, tests, written),
    ensures
        worth_any(w, of, at, row_comes(w, template, absent, args, tests, written, at)),
{
    let out = row_comes(w, template, absent, args, tests, written, at);
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies comes(
        w,
        x,
        at,
        out,
    ) by {
        assert forall|here: Scope| #[trigger] alike(here, at) implies out(term(w, x, here)) by {
            assert(row_gave(
                w,
                template,
                absent,
                args,
                tests,
                written,
                at,
                given,
                of.formal(),
                x,
                here,
                term(w, x, here),
            ));
        }
        reveal(comes);
    }
}

/// Whether a predicate read from a row filled with such arguments says this at
/// a place.
pub open spec fn row_said(
    w: World,
    template: Template,
    args: Seq<Comes>,
    tests: Map<int, May>,
    written: Map<int, formal::Json>,
    at: Scope,
    given: Seq<Given>,
    j: formal::Json,
    p: means::Predicate,
    here: Scope,
    t: Fate<Truth>,
) -> bool {
    &&& given_for(w, given, at, args, tests, written)
    &&& row_gives(template, None, given, j)
    &&& says(j, p)
    &&& alike(here, at)
    &&& t == pred(w, p, here)
}

/// What a row that is a predicate comes to.
pub open spec fn row_may(
    w: World,
    template: Template,
    args: Seq<Comes>,
    tests: Map<int, May>,
    written: Map<int, formal::Json>,
    at: Scope,
) -> May {
    |t: Fate<Truth>|
        exists|given: Seq<Given>, j: formal::Json, p: means::Predicate, here: Scope| #[trigger]
            row_said(w, template, args, tests, written, at, given, j, p, here, t)
}

/// A predicate that a row makes of its arguments comes to what the row does.
pub proof fn lemma_row_may(
    w: World,
    of: Predicate,
    template: Template,
    given: Seq<Given>,
    args: Seq<Comes>,
    tests: Map<int, May>,
    written: Map<int, formal::Json>,
    at: Scope,
)
    requires
        row_gives(template, None, given, of.formal()),
        given_for(w, given, at, args, tests, written),
    ensures
        may_be(w, of, at, row_may(w, template, args, tests, written, at)),
{
    let out = row_may(w, template, args, tests, written, at);
    assert forall|p: means::Predicate| #[trigger] says(of.formal(), p) implies comes_to(
        w,
        p,
        at,
        out,
    ) by {
        assert forall|here: Scope| #[trigger] alike(here, at) implies out(pred(w, p, here)) by {
            assert(row_said(
                w,
                template,
                args,
                tests,
                written,
                at,
                given,
                of.formal(),
                p,
                here,
                pred(w, p, here),
            ));
        }
        reveal(comes_to);
    }
}

} // verus!
