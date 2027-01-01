//! What an expression does with the values of its parts: the operators, and `!`.
//!
//! What is proved, of values that are one string each: a calculation is worth what
//! `meaning`'s `applied` gives, `==` and an order hold where it says so, and a value that
//! is `true`, `false` or nothing is made of the two conditions that say which.

use opentide_core::ByteSpan;
use opentide_cql::reading::Operator;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Sign;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken, taken_if};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, reads_lists, some_list, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic, number, operand};
#[cfg(verus_keep_ghost)]
use opentide_semantics::stood::lemma_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, key, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::{comes_out, lemma_call_worth, made_call};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Constant, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, case_says, cases_say, each as each_json, each_says, lemma_dressed_term, says,
    says_term, terms_say,
};
use crate::placed::{self, plain_term, put, term};
use crate::tested::{How, tested};
#[cfg(verus_keep_ghost)]
use crate::tested::{asking, lemma_made_open, lemma_made_so_tells, lemma_open_tells};
#[cfg(verus_keep_ghost)]
use crate::told::algebra::lemma_choose_gives;
#[cfg(verus_keep_ghost)]
use crate::told::{
    gives, lemma_all_tells, lemma_constant_worth, lemma_present_tells, lemma_text_worth, tells,
    there, true_when, worth,
};
#[cfg(verus_keep_ghost)]
use crate::words::Case;
use crate::words::{As, Truth};

use super::Lowerer;
#[cfg(verus_keep_ghost)]
use super::compared::{lemma_number_compare, lemma_one_passes, lemma_read_as, one_or_nought};
#[cfg(verus_keep_ghost)]
use super::filter::lemma_as_dressed;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    Asked, Ty as Kinds, applied, boolean, calculates, counted, equal, negation, open_name, ordered,
    other, same_number, same_text,
};
#[cfg(verus_keep_ghost)]
use super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::terms::lemma_operation_named;

verus! {

/// What one of the three operations that take no option gives.
pub(super) open spec fn operation(name: Text) -> Option<Operation> {
    if name == "add"@ {
        Some(Operation::Add)
    } else if name == "subtract"@ {
        Some(Operation::Subtract)
    } else if name == "multiply"@ {
        Some(Operation::Multiply)
    } else {
        None
    }
}

/// Its function.
spec fn doing(of: Operation) -> means::Function {
    match of {
        Operation::Add => means::Function::Add,
        Operation::Subtract => means::Function::Subtract,
        Operation::Multiply => means::Function::Multiply,
    }
}

proof fn lemma_does(
    e: Env,
    of: Operation,
    xs: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        xs.len() == 2,
    ensures
        function(e, doing(of), xs, inner) == Ok::<Value, Stop>(arithmetic(of, xs[0], xs[1])),
{
    reveal(function);
}

/// A calculation gives that of any two values, each one string.
proof fn lemma_operation(e: Env, of: Operation, a: Value, b: Value)
    requires
        one_string(a),
        one_string(b),
    ensures
        comes_out(e, doing(of), seq![a, b], arithmetic(of, a, b)),
{
    let f = doing(of);
    let values = seq![a, b];
    assert(one(a) == a && one(b) == b);
    assert(values.map_values(|v: Value| one(v)) =~= values);
    assert(values[0] == a && values[1] == b);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, values, false, inner) == Ok::<Value, Stop>(arithmetic(of, a, b)) by {
        reveal(call);
        assert(!reads_lists(f));
        if a is Missing || b is Missing {
            assert(some_missing(values));
            assert(operand(a) is None || operand(b) is None);
        } else {
            assert(!some_missing(values));
            assert(!some_list(values, 0));
            lemma_does(e, of, values, inner);
        }
    }
}

/// Texts of two values, as the definition compares them.
proof fn lemma_texts(e: Env, own: Map<Text, Text>, v: Value, u: Value)
    requires
        one_string(v),
        one_string(u),
    ensures
        (compare(e, own, asking(means::Op::Eq, Case::Exact, Some(As::Str)), v, u) is True)
            == same_text(v, u),
{
    hide(opentide_semantics::text::read_number);
    assert(one(v) == v && one(u) == u);
    reveal(compare);
}

/// Two values that are numbers where both read as numbers, and else texts.
proof fn lemma_auto(e: Env, own: Map<Text, Text>, v: Value, u: Value)
    requires
        one_string(v),
        one_string(u),
    ensures
        (compare(e, own, asking(means::Op::Eq, Case::Exact, Some(As::Auto)), v, u) is True) == (
        if number(v) is Some && number(u) is Some {
            same_number(v, u)
        } else {
            same_text(v, u)
        }),
{
    hide(opentide_semantics::text::read_number);
    hide(opentide_semantics::value::keys);
    assert(one(v) == v && one(u) == u);
    reveal(counted);
    reveal(compare);
    lemma_reads_a_number(v);
    lemma_reads_a_number(u);
    if number(v) is Some && number(u) is Some {
        let (x, y) = (number(v)->0, number(u)->0);
        assert(opentide_semantics::test::folded(Case::Exact, x) == x);
        assert(opentide_semantics::test::folded(Case::Exact, y) == y);
        assert(counted(v) == Some(x) && counted(u) == Some(y));
    }
}

/// What is read as a number is a whole one or a double.
pub(super) proof fn lemma_reads_a_number(v: Value)
    ensures
        number(v) matches Some(x) ==> x is Int || x is Real,
{
    reveal(opentide_semantics::text::read_number);
}

/// A term chosen by two conditions of which one at most holds.
proof fn lemma_chosen(
    w: World,
    r: Term,
    cases: Seq<(Predicate, Term)>,
    s: Scope,
    yes: bool,
    no: bool,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Choose(ps, last) && cases_say(
                cases,
                ps,
            ) && last is None),
        cases.len() == 2,
        true_when(w, cases[0].0, s, yes),
        true_when(w, cases[1].0, s, no),
        worth(w, cases[0].1, s, Value::Bool(true)),
        worth(w, cases[1].1, s, Value::Bool(false)),
    ensures
        worth(w, r, s, either(yes, no)),
{
    let v = either(yes, no);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, v) by {
        let ps = x->Choose_0;
        assert(says(cases[0].0.formal(), ps[0].0) && says_term(cases[0].1.formal(), ps[0].1));
        assert(says(cases[1].0.formal(), ps[1].0) && says_term(cases[1].1.formal(), ps[1].1));
        lemma_choose_gives(
            w,
            ps,
            x->Choose_1,
            s,
            if yes {
                0
            } else if no {
                1
            } else {
                2
            },
            seq![yes, no],
            v,
        );
    }
}

/// `true`, `false` or nothing, by the conditions that say which.
pub(super) open spec fn either(yes: bool, no: bool) -> Value {
    if yes {
        Value::Bool(true)
    } else if no {
        Value::Bool(false)
    } else {
        Value::Missing
    }
}

/// Which way `!` turns a value: `(true, false)` where it is taken as true.
pub(super) open spec fn turned(v: Value) -> (bool, bool) {
    (negation(v) == Value::Bool(false), negation(v) == Value::Bool(true))
}

/// A value that is `true`, `false` or nothing is taken as what it is.
pub(super) proof fn lemma_turned(yes: bool, no: bool)
    requires
        !(yes && no),
    ensures
        turned(either(yes, no)) == (yes, no),
        negation(either(yes, no)) == either(no, yes),
        boolean(either(yes, no)) == Some(true) <==> yes,
{
    reveal_strlit("true");
    reveal_strlit("false");
    assert("true"@.len() != "false"@.len());
    if !yes && !no {
        assert(number(Value::Missing) is None);
    }
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// A calculation of two values that takes no option.
    #[verus_spec(r =>
        requires
            operation(name@) is Some,
        ensures
            forall|w: World, s: Scope, u: Value, v: Value|
                #![trigger worth(w, a, s, u), worth(w, b, s, v)]
                worth(w, a, s, u) && worth(w, b, s, v) && one_string(u) && one_string(v)
                    ==> worth(w, r, s, arithmetic(operation(name@)->0, u, v)),
    )]
    fn calculated(&self, name: &str, a: Term, b: Term, written: &str, at: ByteSpan) -> Term {
        proof_decl! { let ghost (x, y) = (a, b); }
        let args = vec![a, b];
        proof_decl! { let ghost given = args@; }
        let made = Term::call(name, args);
        proof_decl! { let ghost first = made; }
        let made = made.written(written);
        proof_decl! { let ghost second = made; }
        let r = term(&self.s, made, at);
        proof! {
            let of = operation(name@)->0;
            assert(given =~= seq![x, y]);
            reveal_strlit("add");
            reveal_strlit("subtract");
            reveal_strlit("multiply");
            assert forall|t: means::Term| #[trigger] says_term(r.formal(), t) implies (
                t matches means::Term::Call(g, xs, false) && g == doing(of) && terms_say(each_json(given), xs)) by {
                assert(says_term(second.formal(), t));
                lemma_dressed_term(second.formal(), first.formal(), t);
                lemma_operation_named(name@, given, t);
            }
            assert(made_call(r, doing(of), given));
            assert forall|w: World, s: Scope, u: Value, v: Value|
                #![trigger worth(w, x, s, u), worth(w, y, s, v)]
                worth(w, x, s, u) && worth(w, y, s, v) && one_string(u) && one_string(v)
                    implies worth(w, r, s, arithmetic(of, u, v)) by {
                lemma_operation(w.env, of, u, v);
                lemma_call_worth(w, r, doing(of), given, s, seq![u, v], arithmetic(of, u, v));
            }
        }
        r
    }

    /// A comparison of two values, both read as one type.
    #[verus_spec(r =>
        requires
            op matches Op::Eq(None) || op is Lt || op is Le || op is Gt || op is Ge,
            to is Str ==> op is Eq,
            to is Str || to is Number,
        ensures
            forall|w: World, s: Scope, u: Value, v: Value|
                #![trigger worth(w, a, s, u), worth(w, b, s, v)]
                worth(w, a, s, u) && worth(w, b, s, v) && one_string(u) && one_string(v)
                    ==> true_when(w, r, s, stands(op, to, u, v)),
    )]
    pub(super) fn beside(&self, a: Term, op: Op, b: Term, to: As, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost (x, y, does) = (a, b, op); }
        let how = How {
            all: false,
            every: None,
            converted: Some(to),
            negated: false,
            missing: Truth::False,
        };
        let values = vec![b];
        proof_decl! { let ghost given = values@; }
        let made = tested(a, op, values, how);
        let r = put(&self.s, made, at);
        proof! {
            assert(given =~= seq![y]);
            assert forall|w: World, s: Scope, u: Value, v: Value|
                #![trigger worth(w, x, s, u), worth(w, y, s, v)]
                worth(w, x, s, u) && worth(w, y, s, v) && one_string(u) && one_string(v)
                    implies true_when(w, r, s, stands(does, to, u, v)) by {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, stands(does, to, u, v)) by {
                    assert(says(made.formal(), p));
                    let t = p->Test_0;
                    lemma_made_so_tells(w, p, x, does, given, how, s, u, seq![v]);
                    lemma_read_as(does, t);
                    lemma_one_passes(w.env, w.module.tokenizers, t.op, Case::Exact, how, u, v);
                    if to is Str {
                        lemma_texts(w.env, w.module.tokenizers, u, v);
                    } else {
                        lemma_number_compare(w.env, w.module.tokenizers, t.op, u, v);
                    }
                }
            }
        }
        r
    }

    /// `==` of two values that nothing is known of: as numbers where both read as
    /// numbers, or as texts, and nobody says which.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, u: Value, v: Value|
                #![trigger q.env, worth(w, a, s, u), worth(w, b, s, v)]
                q.env == w.env && worth(w, a, s, u) && worth(w, b, s, v) && one_string(u) && one_string(v)
                    ==> true_when(w, r, s, equal(q, u, Kinds::Any, v, Kinds::Any)),
    )]
    pub(super) fn beside_openly(&self, a: Term, b: Term, at: ByteSpan) -> Predicate {
        let why = self.unknown("expression_equality");
        proof_decl! { let ghost (x, y, named) = (a, b, why); }
        let values = vec![b];
        proof_decl! { let ghost given = values@; }
        let test = Predicate::test(a, Op::Eq(None), values, Truth::False);
        proof_decl! { let ghost bare = test.formal(); }
        let made = test.converted(Choice::open(&why, As::Auto, As::Str));
        let r = put(&self.s, made, at);
        proof! {
            assert(given =~= seq![y]);
            let how = How { all: false, every: None, converted: None, negated: false, missing: Truth::False };
            As::Str.lemma_reads();
            As::Auto.lemma_reads();
            assert forall|q: Asked, w: World, s: Scope, u: Value, v: Value|
                #![trigger q.env, worth(w, x, s, u), worth(w, y, s, v)]
                q.env == w.env && worth(w, x, s, u) && worth(w, y, s, v) && one_string(u) && one_string(v)
                    implies true_when(w, r, s, equal(q, u, Kinds::Any, v, Kinds::Any)) by {
                let to = if other(q, "expression_equality"@) { As::Str } else { As::Auto };
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p)
                    implies tells(w, p, s, equal(q, u, Kinds::Any, v, Kinds::Any)) by {
                    assert(says(made.formal(), p));
                    lemma_made_open(seq![bare, made.formal(), made.formal()], x, Op::Eq(None), given, how, named, As::Auto, As::Str, p);
                    let t = p->Test_0;
                    lemma_read_as(Op::Eq(None), t);
                    assert(taken_if(w.env, t.convert) == Some(to));
                    let done = How { converted: Some(to), ..how };
                    assert(gives(w, t.test, s, u));
                    assert(says_term(given[0].formal(), t.values[0]));
                    lemma_open_tells(w, t, done, to, s, u, v);
                    lemma_one_passes(w.env, w.module.tokenizers, t.op, Case::Exact, done, u, v);
                    lemma_texts(w.env, w.module.tokenizers, u, v);
                    lemma_auto(w.env, w.module.tokenizers, u, v);
                }
            }
        }
        r
    }

    /// Whether both of two values are there.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, u: Value, v: Value|
                #![trigger worth(w, a, s, u), worth(w, b, s, v)]
                worth(w, a, s, u) && worth(w, b, s, v) ==> true_when(w, r, s, there(u) && there(v)),
    )]
    pub(super) fn both_there(&self, a: Term, b: Term, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost (x, y) = (a, b); }
        let first = put(&self.s, Predicate::present(a), at);
        let second = put(&self.s, Predicate::present(b), at);
        proof_decl! { let ghost (one_there, other_there) = (first, second); }
        let of = vec![first, second];
        proof_decl! { let ghost given = of@; }
        let made = Predicate::all(of);
        let r = put(&self.s, made, at);
        proof! {
            assert(given =~= seq![one_there, other_there]);
            assert forall|w: World, s: Scope, u: Value, v: Value|
                #![trigger worth(w, x, s, u), worth(w, y, s, v)]
                worth(w, x, s, u) && worth(w, y, s, v) implies true_when(w, r, s, there(u) && there(v)) by {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, there(u) && there(v)) by {
                    assert(says(made.formal(), p));
                    let ps = p->All_0;
                    assert(each_says(given, ps));
                    assert(says(given[0].formal(), ps[0]) && says(given[1].formal(), ps[1]));
                    lemma_present_tells(w, ps[0]->Present_0, s, u);
                    lemma_present_tells(w, ps[1]->Present_0, s, v);
                    let hold = seq![there(u), there(v)];
                    lemma_all_tells(w, ps, s, hold);
                    assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == (there(u) && there(v))) by {
                        if forall|i: int| 0 <= i < hold.len() ==> hold[i] {
                            assert(hold[0] && hold[1]);
                        }
                    }
                }
            }
        }
        r
    }

    /// `true`, `false` or nothing, by the conditions that say which.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, y: bool, n: bool|
                #![trigger true_when(w, yes, s, y), true_when(w, no, s, n)]
                true_when(w, yes, s, y) && true_when(w, no, s, n) ==> worth(w, r, s, either(y, n)),
    )]
    pub(super) fn decided(&self, yes: Predicate, no: Predicate, at: ByteSpan) -> Term {
        proof_decl! { let ghost (is, isnt) = (yes, no); }
        let true_ = Term::constant(Constant::Bool(true));
        let false_ = Term::constant(Constant::Bool(false));
        proof_decl! { let ghost (t, f) = (true_, false_); }
        let true_ = plain_term(&self.s, true_, at);
        let false_ = plain_term(&self.s, false_, at);
        proof_decl! { let ghost (a, b) = (true_, false_); }
        let cases = vec![(yes, true_), (no, false_)];
        proof_decl! { let ghost given = cases@; }
        let made = Term::choose(cases, None);
        let r = term(&self.s, made, at);
        proof! {
            assert(given =~= seq![(is, a), (isnt, b)]);
            assert forall|w: World, s: Scope, y: bool, n: bool|
                #![trigger true_when(w, is, s, y), true_when(w, isnt, s, n)]
                true_when(w, is, s, y) && true_when(w, isnt, s, n) implies worth(w, r, s, either(y, n)) by {
                lemma_constant_worth(w, Constant::Bool(true), t, s);
                lemma_constant_worth(w, Constant::Bool(false), f, s);
                assert(worth(w, a, s, Value::Bool(true)));
                assert(worth(w, b, s, Value::Bool(false)));
                lemma_chosen(w, r, given, s, y, n);
            }
        }
        r
    }

    /// The text of a value is this one.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value| #[trigger] worth(w, of, s, v) && one_string(v)
                ==> true_when(w, r, s, as_text(v) == Some(text@)),
    )]
    pub(super) fn reads_as(&self, of: Term, text: &str, at: ByteSpan) -> Predicate {
        let made = Term::text(text);
        proof_decl! { let ghost first = made; }
        let word = plain_term(&self.s, made, at);
        proof_decl! { let ghost (x, y) = (of, word); }
        let r = self.beside(of, Op::Eq(None), word, As::Str, at);
        proof! {
            assert forall|w: World, s: Scope, v: Value| #[trigger] worth(w, x, s, v) && one_string(v)
                implies true_when(w, r, s, as_text(v) == Some(text@)) by {
                lemma_text_worth(w, first, s, text@);
                assert(worth(w, y, s, Value::Str(text@)));
                assert(stands(Op::Eq(None), As::Str, v, Value::Str(text@)) == (as_text(v) == Some(text@)));
            }
        }
        r
    }

    /// A calculation of two values. No page says which sign `%` gives for a negative number.
    #[verus_spec(r =>
        requires
            calculates(op),
        ensures
            forall|q: Asked, w: World, s: Scope, u: Value, v: Value, ku: Kinds, kv: Kinds|
                #![trigger worth(w, a, s, u), worth(w, b, s, v), applied(q, op, u, ku, v, kv)]
                q.env == w.env && worth(w, a, s, u) && worth(w, b, s, v) && one_string(u) && one_string(v)
                    ==> worth(w, r, s, applied(q, op, u, ku, v, kv)),
    )]
    pub(super) fn calculation(&self, op: Operator, a: Term, b: Term, at: ByteSpan) -> Term {
        proof! {
            reveal_strlit("add");
            reveal_strlit("subtract");
            reveal_strlit("multiply");
            assert("add"@.len() == 3 && "subtract"@.len() == 8 && "multiply"@.len() == 8);
            assert("subtract"@[0] == 's' && "multiply"@[0] == 'm');
        }
        match op {
            Operator::Add => self.calculated("add", a, b, as_written(op), at),
            Operator::Subtract => self.calculated("subtract", a, b, as_written(op), at),
            Operator::Multiply => self.calculated("multiply", a, b, as_written(op), at),
            Operator::Divide => self.divided(a, b, as_written(op), at),
            _ => self.left_over(a, b, as_written(op), at),
        }
    }

    /// One of two conditions, or both.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, x: bool, y: bool|
                #![trigger true_when(w, a, s, x), true_when(w, b, s, y)]
                true_when(w, a, s, x) && true_when(w, b, s, y) ==> true_when(w, r, s, x || y),
    )]
    fn one_of(&self, a: Predicate, b: Predicate, at: ByteSpan) -> Predicate {
        let of = vec![a, b];
        proof_decl! { let ghost given = of@; }
        let r = placed::any(&self.s, of, at);
        proof! {
            assert forall|w: World, s: Scope, x: bool, y: bool|
                #![trigger true_when(w, a, s, x), true_when(w, b, s, y)]
                true_when(w, a, s, x) && true_when(w, b, s, y) implies true_when(w, r, s, x || y) by {
                let hold = seq![x, y];
                assert(given =~= seq![a, b]);
                assert(placed::each_when(w, given, s, hold));
                assert(hold[0] == x && hold[1] == y);
                assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == (x || y));
            }
        }
        r
    }

    /// The conditions that say which way `!` turns a value: whether it is taken as true,
    /// and whether as false. "The logical negation of a boolean value, or whether a
    /// numerical value is equal to 0" (syntax-expressions).
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value| #[trigger] worth(w, of, s, v) && one_string(v)
                ==> true_when(w, r.0, s, turned(v).0) && true_when(w, r.1, s, turned(v).1),
    )]
    pub(super) fn asks(&self, of: Term, at: ByteSpan) -> (Predicate, Predicate) {
        proof_decl! { let ghost x = of; }
        let is = self.reads_as(twice(&of), "true", at);
        let isnt = self.reads_as(twice(&of), "false", at);
        let nought = self.whole(0, at);
        proof_decl! { let ghost (t, f, z) = (is, isnt, nought); }
        let zero = self.beside(twice(&of), Op::Eq(None), twice(&nought), As::Number, at);
        let below = self.beside(twice(&of), Op::Lt, twice(&nought), As::Number, at);
        let above = self.beside(of, Op::Gt, nought, As::Number, at);
        proof_decl! { let ghost (o, l, g) = (zero, below, above); }
        let other = self.one_of(below, above, at);
        let not_false = placed::not(&self.s, both_times(&isnt), at);
        proof_decl! { let ghost (lg, nf) = (other, not_false); }
        let some = placed::both(&self.s, not_false, other, at);
        let none = self.one_of(isnt, zero, at);
        let not_true = placed::not(&self.s, both_times(&is), at);
        proof_decl! { let ghost (counts, fo, nt) = (some, none, not_true); }
        let yes = self.one_of(is, some, at);
        let no = placed::both(&self.s, not_true, none, at);
        proof! {
            assert forall|w: World, s: Scope, v: Value| #[trigger] worth(w, x, s, v) && one_string(v)
                implies true_when(w, yes, s, turned(v).0) && true_when(w, no, s, turned(v).1) by {
                let nil = Value::Int(0);
                let (a, b) = (as_text(v) == Some("true"@), as_text(v) == Some("false"@));
                let (c, d, e) = (
                    stands(Op::Eq(None), As::Number, v, nil),
                    stands(Op::Lt, As::Number, v, nil),
                    stands(Op::Gt, As::Number, v, nil),
                );
                assert(worth(w, z, s, nil));
                assert(one_string(nil));
                assert(true_when(w, t, s, a) && true_when(w, f, s, b));
                assert(true_when(w, o, s, c) && true_when(w, l, s, d) && true_when(w, g, s, e));
                assert(true_when(w, lg, s, d || e) && true_when(w, nf, s, !b));
                assert(true_when(w, counts, s, !b && (d || e)));
                assert(true_when(w, fo, s, b || c) && true_when(w, nt, s, !a));
                assert(true_when(w, yes, s, a || (!b && (d || e))));
                assert(true_when(w, no, s, !a && (b || c)));
                lemma_asks(v);
            }
        }
        (yes, no)
    }
}

verus! {

/// Which way `!` turns a value, by the texts and numbers it is compared with.
proof fn lemma_asks(v: Value)
    requires
        one_string(v),
    ensures
        ({
            let (t, f) = (as_text(v) == Some("true"@), as_text(v) == Some("false"@));
            let nought = Value::Int(0);
            &&& turned(v).0 == (t || (!f && (stands(Op::Lt, As::Number, v, nought) || stands(
                Op::Gt,
                As::Number,
                v,
                nought,
            ))))
            &&& turned(v).1 == (!t && (f || stands(Op::Eq(None), As::Number, v, nought)))
        }),
{
    reveal(counted);
    lemma_reads_a_number(v);
    if v is Bool {
        reveal_strlit("true");
        reveal_strlit("false");
        assert("true"@.len() != "false"@.len());
    }
    if let Some(n) = number(v) {
        lemma_keys(key(n), key(Value::Int(0)));
    }
}

} // verus!

verus! {

/// Whether a comparison of two values stands, both read as this type: as a number, a
/// boolean is 1 or 0.
pub(super) open spec fn stands(op: Op, to: As, u: Value, v: Value) -> bool {
    let (x, y) = (one_or_nought(u), one_or_nought(v));
    match op {
        Op::Lt => ordered(Sign::Lt, x, y) == Value::Bool(true),
        Op::Le => ordered(Sign::Le, x, y) == Value::Bool(true),
        Op::Gt => ordered(Sign::Gt, x, y) == Value::Bool(true),
        Op::Ge => ordered(Sign::Ge, x, y) == Value::Bool(true),
        _ => if to is Str {
            same_text(u, v)
        } else {
            same_number(x, y)
        },
    }
}

} // verus!

/// An operator as the query writes it.
// unproved(no-promise): a sentence of what it gives would be this table again.
#[verus_spec()]
fn as_written(op: Operator) -> &'static str {
    match op {
        Operator::Eq => "==",
        Operator::Ne => "!=",
        Operator::Lt => "<",
        Operator::Le => "<=",
        Operator::Gt => ">",
        Operator::Ge => ">=",
        Operator::Link => "<=>",
        Operator::Add => "+",
        Operator::Subtract => "-",
        Operator::Multiply => "*",
        Operator::Divide => "/",
        Operator::Modulo => "%",
    }
}

/// A comparison with its operator, as the query writes it.
#[verus_spec(r =>
    ensures
        forall|w: World, s: Scope, x: bool| true_when(w, of, s, x) ==> #[trigger] true_when(w, r, s, x),
)]
pub(super) fn signed(of: Predicate, op: Operator) -> Predicate {
    proof_decl! { let ghost given = of; }
    let r = of.written(as_written(op));
    proof! {
        assert forall|w: World, s: Scope, x: bool| true_when(w, given, s, x) implies #[trigger] true_when(w, r, s, x) by {
            lemma_as_dressed(w, r, given, s, x);
        }
    }
    r
}

/// A term once more, for a value that is read in two places.
#[verus_spec(r =>
    ensures
        forall|w: World, s: Scope, v: Value|
            #![trigger worth(w, *of, s, v)]
            #![trigger worth(w, r, s, v)]
            worth(w, *of, s, v) ==> worth(w, r, s, v),
)]
pub(super) fn twice(of: &Term) -> Term {
    of.again()
}

/// The same of a condition.
#[verus_spec(r =>
    ensures
        forall|w: World, s: Scope, x: bool|
            #![trigger true_when(w, *of, s, x)]
            #![trigger true_when(w, r, s, x)]
            true_when(w, *of, s, x) ==> true_when(w, r, s, x),
)]
pub(super) fn both_times(of: &Predicate) -> Predicate {
    of.again()
}
