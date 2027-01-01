//! Calls of the module's arithmetic, and of the two that choose: each has the value that
//! `opentide_semantics` names, for every value of its arguments.
#[cfg(verus_keep_ghost)]
use crate::called::{
    calls, comes_out, lemma_call_worth, lemma_called, lemma_calls, lemma_option, made_call,
};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{
    call_json, cases_say, each, plainly, put_in, says, says_function, says_term, terms_say,
};
#[cfg(verus_keep_ghost)]
use crate::told::algebra::lemma_choose_gives;
#[cfg(verus_keep_ghost)]
use crate::told::either::lemma_first_there;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, tells, true_when, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, some_list, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic, divide, fraction, modulo, operand, ratio};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, lemma_one_is_settled, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Quotient, Whole};
use vstd::prelude::*;

/// Names, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// The arithmetic of two values.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Work {
    /// The sum.
    Add,
    /// The difference.
    Subtract,
    /// The product.
    Multiply,
    /// The quotient, with its fraction.
    Divide,
    /// What a division leaves that is rounded down.
    Modulo,
}

verus! {

impl Work {
    /// Its name in a module.
    pub open spec fn name(self) -> Seq<char> {
        match self {
            Work::Add => "add"@,
            Work::Subtract => "subtract"@,
            Work::Multiply => "multiply"@,
            Work::Divide => "divide"@,
            Work::Modulo => "modulo"@,
        }
    }

    /// The function it is.
    pub open spec fn function(self) -> means::Function {
        match self {
            Work::Add => means::Function::Add,
            Work::Subtract => means::Function::Subtract,
            Work::Multiply => means::Function::Multiply,
            Work::Divide => means::Function::Divide { result: means::Choice::Set(Quotient::Real) },
            Work::Modulo => means::Function::Modulo { result: means::Choice::Set(Whole::Floor) },
        }
    }

    /// What it gives.
    pub open spec fn gives(self, a: Value, b: Value) -> Value {
        match self {
            Work::Add => arithmetic(Operation::Add, a, b),
            Work::Subtract => arithmetic(Operation::Subtract, a, b),
            Work::Multiply => arithmetic(Operation::Multiply, a, b),
            Work::Divide => divide(a, b, Quotient::Real),
            Work::Modulo => modulo(a, b, Whole::Floor),
        }
    }
}

/// It passes its two arguments on, each as the one value it is, and gives nothing where
/// one is nothing or a list.
#[verifier::spinoff_prover]
proof fn lemma_passed(
    e: Env,
    of: Work,
    a: Value,
    b: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    ensures
        call(e, of.function(), seq![a, b], false, inner) == if one(a) is Missing || one(
            b,
        ) is Missing || one(a) is List || one(b) is List {
            Ok::<Value, Stop>(Value::Missing)
        } else {
            function(e, of.function(), seq![one(a), one(b)], inner)
        },
{
    hide(one);
    reveal(call);
    let args = seq![a, b].map_values(|v: Value| one(v));
    assert(args =~= seq![one(a), one(b)]);
    assert(args[0] == one(a) && args[1] == one(b));
    if some_missing(args) {
        let i = choose|i: int| 0 <= i < args.len() && (#[trigger] args[i]) is Missing;
        assert(i == 0 || i == 1);
    } else if some_list(args, 0) {
        let i = choose|i: int| 0 <= i < args.len() && (#[trigger] args[i]) is List;
        assert(i == 0 || i == 1);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_add(e: Env, a: Value, b: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        function(e, Work::Add.function(), seq![a, b], inner) == Ok::<Value, Stop>(
            Work::Add.gives(a, b),
        ),
{
    hide(arithmetic);
    hide(divide);
    hide(modulo);
    reveal(function);
}

#[verifier::spinoff_prover]
proof fn lemma_subtract(e: Env, a: Value, b: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        function(e, Work::Subtract.function(), seq![a, b], inner) == Ok::<Value, Stop>(
            Work::Subtract.gives(a, b),
        ),
{
    hide(arithmetic);
    hide(divide);
    hide(modulo);
    reveal(function);
}

#[verifier::spinoff_prover]
proof fn lemma_multiply(e: Env, a: Value, b: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        function(e, Work::Multiply.function(), seq![a, b], inner) == Ok::<Value, Stop>(
            Work::Multiply.gives(a, b),
        ),
{
    hide(arithmetic);
    hide(divide);
    hide(modulo);
    reveal(function);
}

#[verifier::spinoff_prover]
proof fn lemma_divide(e: Env, a: Value, b: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        function(e, Work::Divide.function(), seq![a, b], inner) == Ok::<Value, Stop>(
            Work::Divide.gives(a, b),
        ),
{
    hide(arithmetic);
    hide(divide);
    hide(modulo);
    reveal(function);
}

#[verifier::spinoff_prover]
proof fn lemma_modulo(e: Env, a: Value, b: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        function(e, Work::Modulo.function(), seq![a, b], inner) == Ok::<Value, Stop>(
            Work::Modulo.gives(a, b),
        ),
{
    hide(arithmetic);
    hide(divide);
    hide(modulo);
    reveal(function);
}

/// Its own value.
proof fn lemma_function(
    e: Env,
    of: Work,
    a: Value,
    b: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    ensures
        function(e, of.function(), seq![a, b], inner) == Ok::<Value, Stop>(of.gives(a, b)),
{
    match of {
        Work::Add => lemma_add(e, a, b, inner),
        Work::Subtract => lemma_subtract(e, a, b, inner),
        Work::Multiply => lemma_multiply(e, a, b, inner),
        Work::Divide => lemma_divide(e, a, b, inner),
        Work::Modulo => lemma_modulo(e, a, b, inner),
    }
}

/// It takes each side as the one value it is.
#[verifier::spinoff_prover]
proof fn lemma_sides(of: Work, a: Value, b: Value)
    ensures
        of.gives(a, b) == if one(a) is Missing || one(b) is Missing || one(a) is List || one(
            b,
        ) is List {
            Value::Missing
        } else {
            of.gives(one(a), one(b))
        },
{
    hide(operand);
    hide(one);
    hide(fraction);
    hide(ratio);
    lemma_operand(a);
    lemma_operand(b);
    match of {
        Work::Add => {},
        Work::Subtract => {},
        Work::Multiply => {},
        Work::Divide => {},
        Work::Modulo => {},
    }
}

/// An operand is read as the one value it is; nothing and a list are none.
proof fn lemma_operand(v: Value)
    ensures
        operand(v) == operand(one(v)),
        one(v) is Missing || one(v) is List ==> operand(v) is None,
{
    lemma_one_is_settled(v);
}

/// What it gives for any two values.
#[verifier::spinoff_prover]
proof fn lemma_comes_out(e: Env, of: Work, a: Value, b: Value)
    ensures
        comes_out(e, of.function(), seq![a, b], of.gives(a, b)),
{
    hide(one);
    hide(arithmetic);
    hide(divide);
    hide(modulo);
    lemma_sides(of, a, b);
    let given = seq![a, b];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, of.function(), given, false, inner) == Ok::<Value, Stop>(of.gives(a, b)) by {
        lemma_passed(e, of, a, b, inner);
        lemma_function(e, of, one(a), one(b), inner);
    }
}

/// A call of it is read as it.
#[verifier::spinoff_prover]
proof fn lemma_made(first: Term, r: Term, of: Work, args: Seq<Term>)
    requires
        first.formal() == call_json(of.name(), each(args)),
        match of {
            Work::Divide => put_in(
                first.formal(),
                "result"@,
                formal::Json::Str("real"@),
                r.formal(),
            ),
            Work::Modulo => put_in(
                first.formal(),
                "result"@,
                formal::Json::Str("floor"@),
                r.formal(),
            ),
            _ => r == first,
        },
    ensures
        made_call(r, of.function(), args),
        plainly(r.formal()),
{
    let name = of.name();
    lemma_calls(name, each(args));
    letters!["result" "call" "args" "lists" "field" "const" "row"];
    let v = formal::Json::Str(
        if of is Divide {
            "real"@
        } else {
            "floor"@
        },
    );
    if of is Divide || of is Modulo {
        lemma_option(first.formal(), name, each(args), "result"@, v, r.formal());
    }
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == of.function() && terms_say(
        each(args),
        xs,
    )) by {
        let deep = lemma_called(r.formal(), name, each(args), x);
        lemma_read(r.formal(), of, each(args), deep, x->Call_0);
    }
}

/// The function that such a draft names.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_read(j: formal::Json, of: Work, args: formal::Json, deep: nat, f: means::Function)
    requires
        calls(j, of.name(), args),
        form::function_form(form::readers(deep), j) == Some(f),
        of is Divide ==> get(j, "result"@) == Some(formal::Json::Str("real"@)),
        of is Modulo ==> get(j, "result"@) == Some(formal::Json::Str("floor"@)),
    ensures
        f == of.function(),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil"];
    letters!["result" "real"];
    reveal(form::function_form);
    reveal(form::divide_form);
    reveal(form::modulo_form);
    lemma_word(Quotient::Real, formal::Json::Str("real"@));
    lemma_word(Whole::Floor, formal::Json::Str("floor"@));
}

/// Two values of two terms.
pub open spec fn two_worth(
    w: World,
    left: Term,
    right: Term,
    at: Scope,
    a: Value,
    b: Value,
) -> bool {
    worth(w, left, at, a) && worth(w, right, at, b)
}

} // verus!

/// The arithmetic of two values as a term.
#[must_use]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, a: Value, b: Value| #[trigger] two_worth(w, left, right, at, a, b) ==> worth(w, r, at, of.gives(a, b)),
)]
pub fn work(of: Work, left: Term, right: Term) -> Term {
    let args = vec![left, right];
    proof_decl! { let ghost given = args@; }
    proof! { assert(given =~= seq![left, right]); }
    let first = Term::call(
        match of {
            Work::Add => "add",
            Work::Subtract => "subtract",
            Work::Multiply => "multiply",
            Work::Divide => "divide",
            Work::Modulo => "modulo",
        },
        args,
    );
    proof_decl! { let ghost bare = first; }
    let r = match of {
        Work::Divide => first.with("result", "real"),
        Work::Modulo => first.with("result", "floor"),
        _ => first,
    };
    proof! {
        lemma_made(bare, r, of, given);
        assert forall|w: World, at: Scope, a: Value, b: Value| #[trigger] two_worth(w, left, right, at, a, b) implies worth(w, r, at, of.gives(a, b)) by {
            let values = seq![a, b];
            lemma_comes_out(w.env, of, a, b);
            assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], at, values[i]) by {
                assert(i == 0 || i == 1);
            }
            lemma_call_worth(w, r, of.function(), given, at, values, of.gives(a, b));
        }
    }
    r
}

/// The first of two values that is there.
#[must_use]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, a: Value, b: Value| #[trigger] two_worth(w, value, other, at, a, b) ==> worth(w, r, at, if a is Missing { b } else { a }),
)]
pub fn first_there(value: Term, other: Term) -> Term {
    let args = vec![value, other];
    proof! { assert(args@ =~= seq![value, other]); }
    let r = Term::call("coalesce", args);
    proof! {
        assert forall|w: World, at: Scope, a: Value, b: Value| #[trigger] two_worth(w, value, other, at, a, b) implies worth(w, r, at, if a is Missing { b } else { a }) by {
            lemma_first_there(w, r, value, other, at, a, b);
        }
    }
    r
}

verus! {

/// Whether a condition holds, and what a term is worth.
pub open spec fn one_case(
    w: World,
    when: Predicate,
    then: Term,
    at: Scope,
    holds: bool,
    v: Value,
) -> bool {
    true_when(w, when, at, holds) && worth(w, then, at, v)
}

} // verus!

/// A value where a condition holds, and nothing elsewhere.
#[must_use]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, holds: bool, v: Value| #[trigger] one_case(w, when, then, at, holds, v) ==> worth(w, r, at, if holds { v } else { Value::Missing }),
        forall|w: World, at: Scope| #[trigger] true_when(w, when, at, false) ==> worth(w, r, at, Value::Missing),
)]
pub fn only_where(when: Predicate, then: Term) -> Term {
    let cases = vec![(when, then)];
    proof_decl! { let ghost given = cases@; }
    let r = Term::choose(cases, None);
    proof! {
        assert forall|w: World, at: Scope, holds: bool, v: Value| #[trigger] one_case(w, when, then, at, holds, v) implies worth(w, r, at, if holds { v } else { Value::Missing }) by {
            let u = if holds { v } else { Value::Missing };
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, at, u) by {
                let ps = x->Choose_0;
                assert(cases_say(given, ps));
                assert(given[0] == (when, then));
                assert(says(when.formal(), ps[0].0) && says_term(then.formal(), ps[0].1));
                assert(tells(w, ps[0].0, at, holds));
                assert(gives(w, ps[0].1, at, v));
                lemma_choose_gives(w, ps, None, at, if holds { 0 } else { 1 }, seq![holds], u);
            }
        }
        assert forall|w: World, at: Scope| #[trigger] true_when(w, when, at, false) implies worth(w, r, at, Value::Missing) by {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, at, Value::Missing) by {
                let ps = x->Choose_0;
                assert(cases_say(given, ps));
                assert(given[0] == (when, then));
                assert(says(when.formal(), ps[0].0));
                assert(tells(w, ps[0].0, at, false));
                lemma_choose_gives(w, ps, None, at, 1, seq![false], Value::Missing);
            }
        }
    }
    r
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_mir::{Json, Kind};

    /// The texts of a draft's own keys.
    fn options(of: &Json) -> Vec<(&str, &str)> {
        let Kind::Object(all) = &of.kind else {
            return Vec::new();
        };
        all.iter()
            .filter_map(|(key, value)| match &value.kind {
                Kind::Str(text) => Some((key.as_str(), text.as_str())),
                _ => None,
            })
            .collect()
    }

    #[test]
    fn a_division_says_what_it_gives() {
        let made = |of| work(of, Term::field("a", None), Term::field("b", None));
        for (of, name) in [
            (Work::Add, "add"),
            (Work::Subtract, "subtract"),
            (Work::Multiply, "multiply"),
        ] {
            assert_eq!(options(made(of).draft()), [("call", name)]);
        }
        assert_eq!(
            options(made(Work::Divide).draft()),
            [("call", "divide"), ("result", "real")]
        );
        assert_eq!(
            options(made(Work::Modulo).draft()),
            [("call", "modulo"), ("result", "floor")]
        );
    }
}
