//! What a term of a module comes to, where one value is too little to say: a box
//! of which nothing is known may answer otherwise at another place, drop its row
//! or stop the run. It is `exact`'s way of saying it, for terms.
//!
//! `Comes` is the set of the outcomes that a term may have. `just` is the one of a
//! term without a box; `of_each` is what a function makes of its arguments'.
//!
//! Only ghost code: a normal build has none of it. `drafts` says the same of what
//! the constructors of [`crate::form`] make.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Env, Fate, Reply, Scope, Stop, both, each};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::lineage::each_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{
    World, each_value, first_case, pred, reply, term, time_or_missing, visible,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{
    inner_of, lemma_arguments, lemma_bool, lemma_call, lemma_case, lemma_choose, lemma_open_term,
    lemma_param, lemma_pred, lemma_run, nth_argument, nth_term,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::test;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column, leaves, one, own};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::OnFailure;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::exact::{May, asked, comes_to};
#[cfg(verus_keep_ghost)]
use super::{alike, gives, lemma_plain_gives, second, there};
#[cfg(verus_keep_ghost)]
use crate::form::{Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, lemma_dressed_term, says_term};

#[cfg(verus_keep_ghost)]
pub mod drafts;

verus! {

/// The outcomes that a term may have.
pub type Comes = spec_fn(Fate<Value>) -> bool;

/// This value alone.
pub open spec fn just(v: Value) -> Comes {
    |f: Fate<Value>| f == Ok::<Value, Stop>(v)
}

/// Whether what a term gives is one of these outcomes, wherever in the module it
/// stands.
#[verifier::opaque]
pub open spec fn comes(w: World, x: means::Term, at: Scope, may: Comes) -> bool {
    forall|here: Scope| #[trigger] alike(here, at) ==> may(term(w, x, here))
}

/// The same of a draft's term, if the definition reads it at all.
pub open spec fn worth_any(w: World, of: Term, at: Scope, may: Comes) -> bool {
    forall|x: means::Term| #[trigger] says_term(of.formal(), x) ==> comes(w, x, at, may)
}

/// Some outcomes, each one that its part may have.
pub open spec fn drawn(may: Seq<Comes>, fates: Seq<Fate<Value>>) -> bool {
    fates.len() == may.len() && forall|i: int| 0 <= i < may.len() ==> may[i](#[trigger] fates[i])
}

/// The values of some parts, or the first stop among them.
pub open spec fn in_order(fates: Seq<Fate<Value>>) -> Fate<Seq<Value>> {
    each(fates.len(), |i: int| fates[i])
}

/// What something makes of the values of its parts, which stops where the first
/// of them does.
pub open spec fn of_each(may: Seq<Comes>, make: spec_fn(Seq<Value>) -> Fate<Value>) -> Comes {
    |f: Fate<Value>|
        exists|fates: Seq<Fate<Value>>| #[trigger]
            drawn(may, fates) && f == match in_order(fates) {
                Ok(values) => make(values),
                Err(stop) => Err(stop),
            }
}

/// A truth value as a value: unknown is none.
pub open spec fn as_value(f: Fate<Truth>) -> Fate<Value> {
    match f {
        Ok(Truth::True) => Ok(Value::Bool(true)),
        Ok(Truth::False) => Ok(Value::Bool(false)),
        Ok(Truth::Unknown) => Ok(Value::Missing),
        Err(stop) => Err(stop),
    }
}

/// A value as a truth value: what is no boolean is unknown.
pub open spec fn as_truth(f: Fate<Value>) -> Fate<Truth> {
    match f {
        Ok(v) => Ok(
            match one(v) {
                Value::Bool(true) => Truth::True,
                Value::Bool(false) => Truth::False,
                _ => Truth::Unknown,
            },
        ),
        Err(stop) => Err(stop),
    }
}

/// What a test comes to, as a value.
pub open spec fn told_value(may: May) -> Comes {
    |f: Fate<Value>| exists|t: Fate<Truth>| #[trigger] may(t) && f == as_value(t)
}

/// What a value comes to, as a test.
pub open spec fn told_truth(may: Comes) -> May {
    |t: Fate<Truth>| exists|f: Fate<Value>| #[trigger] may(f) && t == as_truth(f)
}

/// `gives` says that this value is the one outcome.
pub proof fn lemma_gives_comes(w: World, x: means::Term, at: Scope, v: Value)
    ensures
        gives(w, x, at, v) <==> comes(w, x, at, just(v)),
{
    reveal(gives);
    reveal(comes);
    let may = just(v);
    if gives(w, x, at, v) {
        assert forall|here: Scope| #[trigger] alike(here, at) implies may(term(w, x, here)) by {}
    }
    if comes(w, x, at, may) {
        assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(
            u,
        ) && u == v) by {
            assert(may(term(w, x, here)));
        }
    }
}

/// What may be less may be more.
pub proof fn lemma_wider_worth(w: World, x: means::Term, at: Scope, may: Comes, more: Comes)
    requires
        comes(w, x, at, may),
        forall|f: Fate<Value>| #[trigger] may(f) ==> more(f),
    ensures
        comes(w, x, at, more),
{
    reveal(comes);
    assert forall|here: Scope| #[trigger] alike(here, at) implies more(term(w, x, here)) by {
        assert(may(term(w, x, here)));
    }
}

/// The row that a column is read in: the row, or that of a side of a join.
pub open spec fn row_of(at: Scope, side: Option<Text>) -> Seq<(Text, Value)> {
    match side {
        None => at.row,
        Some(side) => if at.of.contains_key(side) {
            at.of[side]
        } else {
            Seq::empty()
        },
    }
}

/// The value of a term that only reads what stands beside it.
pub open spec fn plain_value(w: World, x: means::Term, at: Scope) -> Option<Value> {
    match x {
        means::Term::Field(name, of) => Some(one(column(Value::Map(row_of(at, of)), name))),
        means::Term::Const(v) => Some(v),
        means::Term::Now => Some(Value::Time(w.run.now)),
        means::Term::Start => Some(time_or_missing(w.run.start)),
        means::Term::End => Some(time_or_missing(w.run.end)),
        means::Term::Param(name) => Some(
            if at.params.contains_key(name) {
                at.params[name]
            } else {
                Value::Missing
            },
        ),
        means::Term::Element(name) => Some(
            if at.elements.contains_key(name) {
                at.elements[name]
            } else {
                Value::Missing
            },
        ),
        means::Term::Row => Some(
            Value::List(leaves(Value::Map(at.row.filter(|c: (Text, Value)| !own(c.0))))),
        ),
        means::Term::Columns => Some(Value::List(each_value(visible(at.row)))),
        _ => None,
    }
}

/// Such a term comes to its value alone.
pub proof fn lemma_plain_comes(w: World, x: means::Term, at: Scope)
    requires
        plain_value(w, x, at) is Some,
    ensures
        comes(w, x, at, just(plain_value(w, x, at)->0)),
{
    reveal(comes);
    let may = just(plain_value(w, x, at)->0);
    assert forall|here: Scope| #[trigger] alike(here, at) implies may(term(w, x, here)) by {
        match x {
            means::Term::Field(..) => {
                broadcast use opentide_semantics::spelled::lemma_field;

            },
            means::Term::Const(_) => {
                broadcast use opentide_semantics::spelled::lemma_const;

            },
            means::Term::Param(name) => {
                lemma_param(w, name, here);
            },
            means::Term::Element(name) => {
                broadcast use opentide_semantics::spelled::lemma_element;

            },
            _ => {
                lemma_run(w, x, here);
            },
        }
    }
}

/// Whether a function has no term or predicate of its own to work out.
pub open spec fn no_own(f: means::Function) -> bool {
    !(f is ListMap || f is ListFilter || (f matches means::Function::Bin { origin, .. }
        && origin is Some))
}

/// What stands for the own part of a function that has none.
pub open spec fn nothing_own() -> spec_fn(int, Value) -> Fate<Value> {
    |i: int, v: Value| Ok::<Value, Stop>(Value::Missing)
}

/// What such a function makes of the values of its arguments.
pub open spec fn called(e: Env, f: means::Function, each_element: bool) -> spec_fn(
    Seq<Value>,
) -> Fate<Value> {
    |values: Seq<Value>| call(e, f, values, each_element, nothing_own())
}

/// What the terms of a list give, one by one.
pub open spec fn heard_terms(w: World, xs: Seq<means::Term>, here: Scope) -> Seq<Fate<Value>> {
    Seq::new(xs.len(), nth_term(w, xs, here))
}

/// Each is an outcome that its term may have.
pub proof fn lemma_heard_terms(
    w: World,
    xs: Seq<means::Term>,
    at: Scope,
    here: Scope,
    may: Seq<Comes>,
)
    requires
        alike(here, at),
        xs.len() == may.len(),
        forall|i: int| 0 <= i < xs.len() ==> comes(w, #[trigger] xs[i], at, may[i]),
    ensures
        drawn(may, heard_terms(w, xs, here)),
        in_order(heard_terms(w, xs, here)) == each(xs.len(), nth_term(w, xs, here)),
{
    reveal(comes);
    let fates = heard_terms(w, xs, here);
    assert forall|i: int| 0 <= i < may.len() implies may[i](#[trigger] fates[i]) by {
        assert(comes(w, xs[i], at, may[i]));
        assert(alike(here.part(i as nat), at));
    }
    each_same(xs.len(), |i: int| fates[i], nth_term(w, xs, here));
}

/// A call comes to what its function makes of what its arguments may be.
pub proof fn lemma_call_comes(
    w: World,
    f: means::Function,
    args: Seq<means::Term>,
    each_element: bool,
    at: Scope,
    may: Seq<Comes>,
)
    requires
        no_own(f),
        args.len() == may.len(),
        forall|i: int| 0 <= i < args.len() ==> comes(w, #[trigger] args[i], at, may[i]),
    ensures
        comes(
            w,
            means::Term::Call(f, args, each_element),
            at,
            of_each(may, called(w.env, f, each_element)),
        ),
{
    let x = means::Term::Call(f, args, each_element);
    let make = called(w.env, f, each_element);
    let out = of_each(may, make);
    assert forall|here: Scope| #[trigger] alike(here, at) implies out(term(w, x, here)) by {
        lemma_call(w, f, args, each_element, here);
        lemma_heard_terms(w, args, at, here, may);
        let own = inner_of(w, f, here.part(args.len()));
        assert(own =~= nothing_own());
        let fates = heard_terms(w, args, here);
        assert(drawn(may, fates));
    }
    reveal(comes);
}

/// Values that are the one outcome of each part give what is made of them.
pub proof fn lemma_only_each(
    values: Seq<Value>,
    make: spec_fn(Seq<Value>) -> Fate<Value>,
    f: Fate<Value>,
)
    requires
        of_each(justs(values), make)(f),
    ensures
        f == make(values),
{
    let may = justs(values);
    let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
        drawn(may, fates) && f == match in_order(fates) {
            Ok(values) => make(values),
            Err(stop) => Err(stop),
        };
    let nth = |i: int| fates[i];
    assert forall|i: int| 0 <= i < values.len() implies #[trigger] nth(i) == Ok::<Value, Stop>(
        values[i],
    ) by {
        assert(may[i](fates[i]));
    }
    super::lemma_each(values.len(), nth);
    if let Ok(of) = each(values.len(), nth) {
        assert forall|i: int| 0 <= i < values.len() implies of[i] == values[i] by {
            assert(nth(i) == Ok::<Value, Stop>(of[i]));
        }
        assert(of =~= values);
    }
}

/// Each of these alone.
pub open spec fn justs(values: Seq<Value>) -> Seq<Comes> {
    values.map_values(|v: Value| just(v))
}

/// Whether the cases of a `choose`, each by what its test and its value may be,
/// and then what stands where none is true, may come to this. The first case
/// whose test is true is taken, and a test or a value that stops, stops.
pub open spec fn chooses(cases: Seq<(May, Comes)>, other: Option<Comes>, f: Fate<Value>) -> bool
    decreases cases.len(),
{
    if cases.len() == 0 {
        match other {
            Some(may) => may(f),
            None => f == Ok::<Value, Stop>(Value::Missing),
        }
    } else {
        let (when, then) = cases[0];
        ||| f matches Err(stop) && when(Err(stop))
        ||| when(Ok(Truth::True)) && then(f)
        ||| (when(Ok(Truth::False)) || when(Ok(Truth::Unknown))) && chooses(
            cases.drop_first(),
            other,
            f,
        )
    }
}

/// What a `choose` of such cases comes to.
pub open spec fn chosen(cases: Seq<(May, Comes)>, other: Option<Comes>) -> Comes {
    |f: Fate<Value>| chooses(cases, other, f)
}

/// Whether what stands where no case is true is as it may be.
pub open spec fn other_comes(
    w: World,
    otherwise: Option<Box<means::Term>>,
    at: Scope,
    other: Option<Comes>,
) -> bool {
    match (otherwise, other) {
        (Some(x), Some(may)) => comes(w, *x, at, may),
        (None, None) => true,
        _ => false,
    }
}

/// What the cases from one on give, and then what stands behind them.
spec fn taken_from(
    w: World,
    cases: Seq<(means::Predicate, means::Term)>,
    otherwise: Option<Box<means::Term>>,
    here: Scope,
    i: nat,
) -> Fate<Value> {
    match first_case(w, cases, here, i) {
        Err(stop) => Err(stop),
        Ok(Some(v)) => Ok(v),
        Ok(None) => match otherwise {
            Some(x) => term(w, *x, here.part(cases.len())),
            None => Ok(Value::Missing),
        },
    }
}

/// What the cases from one on give is what they may.
proof fn lemma_cases_from(
    w: World,
    cases: Seq<(means::Predicate, means::Term)>,
    otherwise: Option<Box<means::Term>>,
    at: Scope,
    here: Scope,
    may: Seq<(May, Comes)>,
    other: Option<Comes>,
    i: nat,
)
    requires
        alike(here, at),
        i <= cases.len(),
        cases.len() == may.len(),
        forall|k: int|
            0 <= k < cases.len() ==> comes_to(w, (#[trigger] cases[k]).0, at, may[k].0) && comes(
                w,
                cases[k].1,
                at,
                may[k].1,
            ),
        other_comes(w, otherwise, at, other),
    ensures
        chooses(may.skip(i as int), other, taken_from(w, cases, otherwise, here, i)),
    decreases cases.len() - i,
{
    let rest = may.skip(i as int);
    let f = taken_from(w, cases, otherwise, here, i);
    lemma_case(w, cases, here, i);
    if i == cases.len() {
        assert(rest.len() == 0);
        if let Some(x) = otherwise {
            reveal(comes);
            assert(alike(here.part(cases.len()), at));
        }
    } else {
        let (when, then) = rest[0];
        assert(rest[0] == may[i as int]);
        assert(rest.drop_first() =~= may.skip(i + 1 as int));
        let part = here.part(i);
        assert(alike(part, at));
        assert(comes_to(w, cases[i as int].0, at, may[i as int].0));
        assert(comes(w, cases[i as int].1, at, may[i as int].1));
        assert(when(pred(w, cases[i as int].0, part))) by {
            reveal(comes_to);
        }
        assert(then(term(w, cases[i as int].1, part))) by {
            reveal(comes);
        }
        match pred(w, cases[i as int].0, part) {
            Ok(Truth::True) => {},
            Ok(_) => {
                lemma_cases_from(w, cases, otherwise, at, here, may, other, i + 1);
            },
            Err(_) => {},
        }
    }
}

/// A `choose` comes to what its cases choose.
pub proof fn lemma_choose_comes(
    w: World,
    cases: Seq<(means::Predicate, means::Term)>,
    otherwise: Option<Box<means::Term>>,
    at: Scope,
    may: Seq<(May, Comes)>,
    other: Option<Comes>,
)
    requires
        cases.len() == may.len(),
        forall|k: int|
            0 <= k < cases.len() ==> comes_to(w, (#[trigger] cases[k]).0, at, may[k].0) && comes(
                w,
                cases[k].1,
                at,
                may[k].1,
            ),
        other_comes(w, otherwise, at, other),
    ensures
        comes(w, means::Term::Choose(cases, otherwise), at, chosen(may, other)),
{
    let x = means::Term::Choose(cases, otherwise);
    let out = chosen(may, other);
    assert forall|here: Scope| #[trigger] alike(here, at) implies out(term(w, x, here)) by {
        lemma_choose(w, cases, otherwise, here);
        lemma_cases_from(w, cases, otherwise, at, here, may, other, 0);
        assert(may.skip(0) =~= may);
        assert(term(w, x, here) == taken_from(w, cases, otherwise, here, 0));
    }
    reveal(comes);
}

/// A predicate as a value comes to the values of its outcomes.
pub proof fn lemma_bool_comes(w: World, p: means::Predicate, at: Scope, may: May)
    requires
        comes_to(w, p, at, may),
    ensures
        comes(w, means::Term::Bool(Box::new(p)), at, told_value(may)),
{
    let x = means::Term::Bool(Box::new(p));
    let out = told_value(may);
    assert forall|here: Scope| #[trigger] alike(here, at) implies out(term(w, x, here)) by {
        lemma_bool(w, Box::new(p), here);
        assert(may(pred(w, p, here))) by {
            reveal(comes_to);
        }
        assert(term(w, x, here) == as_value(pred(w, p, here)));
    }
    reveal(comes);
}

/// The truth of a term comes to the truth values of its outcomes.
pub proof fn lemma_truth_of_comes(w: World, x: means::Term, at: Scope, may: Comes)
    requires
        comes(w, x, at, may),
    ensures
        comes_to(w, means::Predicate::Truth(x), at, told_truth(may)),
{
    let p = means::Predicate::Truth(x);
    let out = told_truth(may);
    assert forall|here: Scope| #[trigger] alike(here, at) implies out(pred(w, p, here)) by {
        lemma_pred(w, p, here);
        assert(may(term(w, x, here))) by {
            reveal(comes);
        }
        assert(pred(w, p, here) == as_truth(term(w, x, here)));
    }
    reveal(comes_to);
}

/// A truth value that is made a value and read again is the same.
pub broadcast proof fn lemma_truth_again(f: Fate<Truth>)
    ensures
        #[trigger] as_truth(as_value(f)) == f,
{
}

/// One of two terms comes to what the one that is taken comes to.
pub proof fn lemma_open_term_comes(
    w: World,
    open: means::Open<means::Term>,
    at: Scope,
    first: Comes,
    other: Comes,
)
    requires
        open.candidates matches Some(of) && of.len() == 2 && comes(w, of[0], at, first) && comes(
            w,
            of[1],
            at,
            other,
        ),
    ensures
        comes(
            w,
            means::Term::Open(open),
            at,
            if second(w.env, open.id) {
                other
            } else {
                first
            },
        ),
{
    let x = means::Term::Open(open);
    let of = open.candidates->0;
    let out = if second(w.env, open.id) {
        other
    } else {
        first
    };
    assert forall|here: Scope| #[trigger] alike(here, at) implies out(term(w, x, here)) by {
        lemma_open_term(w, open, here);
        let nth = (w.env.opened)(open.id).nth;
        if nth == 1 {
            assert(comes(w, of[1], at, other));
            reveal(comes);
        } else {
            assert(comes(w, of[0], at, first));
            reveal(comes);
        }
    }
    reveal(comes);
}

/// Any value at all comes to the one that the environment gives for its name.
pub proof fn lemma_unlisted_term_comes(w: World, open: means::Open<means::Term>, at: Scope)
    requires
        open.candidates is None,
    ensures
        comes(w, means::Term::Open(open), at, just((w.env.opened)(open.id).value)),
{
    let x = means::Term::Open(open);
    let out = just((w.env.opened)(open.id).value);
    assert forall|here: Scope| #[trigger] alike(here, at) implies out(term(w, x, here)) by {
        lemma_open_term(w, open, here);
    }
    reveal(comes);
}

/// What a box comes to when it is asked this.
pub open spec fn replied(e: Env, ask: Ask) -> Fate<Value> {
    match reply(e, ask) {
        Reply::Gives(v) => Ok(v),
        Reply::Fails(OnFailure::Missing) => Ok(Value::Missing),
        Reply::Fails(OnFailure::Drop) => Err(Stop::Row),
        Reply::Fails(OnFailure::Fail) => Err(Stop::Run),
    }
}

/// What the environment answers for a box and the values of its arguments, at
/// one place or another.
pub open spec fn any_reply(e: Env, call: means::Opaque, args: Seq<Value>) -> Comes {
    |f: Fate<Value>| exists|ask: Ask| #[trigger] asked(ask, call, args) && f == replied(e, ask)
}

/// What a box of which nothing is known comes to, over what its arguments may
/// be: a stop of an argument, or an answer for their values.
pub open spec fn unsaid(e: Env, call: means::Opaque, args: Seq<Comes>) -> Comes {
    |f: Fate<Value>|
        exists|fates: Seq<Fate<Value>>| #[trigger]
            drawn(args, fates) && match in_order(fates) {
                Ok(values) => any_reply(e, call, values)(f),
                Err(stop) => f == Err::<Value, Stop>(stop),
            }
}

/// Whether an argument may be this: the row's visible part, or a term's
/// outcomes.
pub open spec fn argument_comes(w: World, of: means::Argument, at: Scope, may: Comes) -> bool {
    match of {
        means::Argument::Row => may(Ok(Value::Map(visible(at.row)))),
        means::Argument::Term(_, x) => comes(w, x, at, may),
    }
}

/// A box comes to an answer the environment has for it.
pub proof fn lemma_box_term_comes(w: World, call: means::Opaque, at: Scope, may: Seq<Comes>)
    requires
        call.args.len() == may.len(),
        forall|i: int|
            0 <= i < may.len() ==> argument_comes(w, #[trigger] call.args[i], at, may[i]),
    ensures
        comes(w, means::Term::Opaque(call), at, unsaid(w.env, call, may)),
{
    let x = means::Term::Opaque(call);
    let out = unsaid(w.env, call, may);
    assert forall|here: Scope| #[trigger] alike(here, at) implies out(term(w, x, here)) by {
        let nth = nth_argument(w, call.args, here);
        let fates = Seq::new(may.len(), nth);
        assert forall|i: int| 0 <= i < may.len() implies may[i](#[trigger] fates[i]) by {
            assert(argument_comes(w, call.args[i], at, may[i]));
            assert(alike(here.part(i as nat), at));
            reveal(comes);
        }
        assert(drawn(may, fates));
        each_same(may.len(), |i: int| fates[i], nth);
        lemma_box_spelled(w, call, here);
        if let Ok(values) = in_order(fates) {
            let ask = Ask { call, args: values, inputs: Seq::empty(), site: here.site };
            assert(asked(ask, call, values));
        }
    }
    reveal(comes);
}

/// A box, over what its arguments give.
proof fn lemma_box_spelled(w: World, call: means::Opaque, at: Scope)
    ensures
        term(w, means::Term::Opaque(call), at) == match each(
            call.args.len(),
            nth_argument(w, call.args, at),
        ) {
            Err(stop) => Err(stop),
            Ok(args) => replied(w.env, Ask { call, args, inputs: Seq::empty(), site: at.site }),
        },
{
    reveal(term);
    lemma_arguments(w, call.args, at);
}

/// Whether there is a value, as `present` says it of an outcome.
pub open spec fn presence(f: Fate<Value>) -> Fate<Truth> {
    match f {
        Ok(v) => Ok(
            if there(v) {
                Truth::True
            } else {
                Truth::False
            },
        ),
        Err(stop) => Err(stop),
    }
}

/// What `present` comes to.
pub open spec fn found(may: Comes) -> May {
    |t: Fate<Truth>| exists|f: Fate<Value>| #[trigger] may(f) && t == presence(f)
}

/// `present` of a term, where an empty list is none.
pub proof fn lemma_present_may(w: World, x: means::Term, at: Scope, may: Comes)
    requires
        comes(w, x, at, may),
    ensures
        comes_to(w, means::Predicate::Present(x, means::Choice::Set(false)), at, found(may)),
{
    let p = means::Predicate::Present(x, means::Choice::Set(false));
    let out = found(may);
    assert forall|here: Scope| #[trigger] alike(here, at) implies out(pred(w, p, here)) by {
        lemma_pred(w, p, here);
        assert(may(term(w, x, here))) by {
            reveal(comes);
        }
        assert(pred(w, p, here) == presence(term(w, x, here)));
    }
    reveal(comes_to);
}

/// What a test makes of its two sides: the tested term's stop comes first.
pub open spec fn compared(
    e: Env,
    tokenizers: Map<Text, Text>,
    p: means::Test,
    f: Fate<Value>,
    values: Fate<Seq<Value>>,
) -> Fate<Truth> {
    match both(f, values) {
        Err(stop) => Err(stop),
        Ok((v, values)) => Ok(test(e, tokenizers, p, v, values)),
    }
}

/// What a test comes to, over what the term it tests and those it is given may
/// be.
pub open spec fn tried(
    e: Env,
    tokenizers: Map<Text, Text>,
    p: means::Test,
    a: Comes,
    b: Seq<Comes>,
) -> May {
    |t: Fate<Truth>|
        exists|f: Fate<Value>, fates: Seq<Fate<Value>>|
            #![trigger a(f), drawn(b, fates)]
            a(f) && drawn(b, fates) && t == compared(e, tokenizers, p, f, in_order(fates))
}

/// A test comes to what the definition says of what its sides may be.
pub proof fn lemma_tried_comes(w: World, p: means::Test, at: Scope, a: Comes, b: Seq<Comes>)
    requires
        comes(w, p.test, at, a),
        p.values.len() == b.len(),
        forall|i: int| 0 <= i < b.len() ==> comes(w, #[trigger] p.values[i], at, b[i]),
    ensures
        comes_to(w, means::Predicate::Test(p), at, tried(w.env, w.module.tokenizers, p, a, b)),
{
    let q = means::Predicate::Test(p);
    let out = tried(w.env, w.module.tokenizers, p, a, b);
    assert forall|here: Scope| #[trigger] alike(here, at) implies out(pred(w, q, here)) by {
        lemma_pred(w, q, here);
        assert(alike(here.part(0), at));
        assert(alike(here.part(1), at));
        let f = term(w, p.test, here.part(0));
        assert(a(f)) by {
            reveal(comes);
        }
        lemma_heard_terms(w, p.values, at, here.part(1), b);
        let fates = heard_terms(w, p.values, here.part(1));
        assert(a(f) && drawn(b, fates));
        assert(pred(w, q, here) == compared(w.env, w.module.tokenizers, p, f, in_order(fates)));
    }
    reveal(comes_to);
}

} // verus!
