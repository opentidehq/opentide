//! Proved: what is known of an expression before there is a row ([`known`]) holds what
//! it gives in every row ([`value`]), where Splunk takes the expression. An `eval`
//! writes the value into a column of which this is said, so the proof of that stage
//! rests on [`lemma_known_holds`].
//!
//! It is proved of the expressions [`done`] names; the others are left to the proof of
//! the expressions (#5244), which states the same of each.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::held::laid_out;
#[cfg(verus_keep_ghost)]
use super::super::super::plain;
#[cfg(verus_keep_ghost)]
use super::super::super::table::Kind;
#[cfg(verus_keep_ghost)]
use super::super::{On, can_hold, field, is_time, known_of, place_of, read};
#[cfg(verus_keep_ghost)]
use super::operators::{compared, computed, negated};
#[cfg(verus_keep_ghost)]
use super::typing::{anything, column, known, refused};
#[cfg(verus_keep_ghost)]
use super::{Made, boxed, made, value};
#[cfg(verus_keep_ghost)]
use crate::told::answer;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Env, Reply};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::Operation;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::read_number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
use vstd::prelude::*;

verus! {

// ---- What the proof takes of the row and of Splunk
/// What Splunk's own answer can be: texts and numbers, one or several, and never a time,
/// which Splunk has as its seconds, nor a map or a truth value. A list of one value is that
/// value.
pub open spec fn as_a_field(v: Value) -> bool {
    &&& one(v) == v
    &&& listed(v).len() <= 0x7fff_ffff_ffff_ffff
    &&& forall|i: int|
        0 <= i < listed(v).len() ==> {
            let x = #[trigger] listed(v)[i];
            !(x is List) && !(x is Map) && !(x is Time) && !(x is Bool) && (x is Missing
                ==> v is Missing)
        }
}

/// Whether every value that Splunk answers, to a box that says nothing of its answer, is
/// one that Splunk can give. Such a box's arguments alone decide its answer: one that stands for a
/// stage says nothing of what it reads, and answers rows (`boxed::boxes_answer`).
pub open spec fn answers_as_splunk(e: Env) -> bool {
    forall|a: Ask|
        a.call.holds is None && a.call.reads is Args && #[trigger] (e.boxes)(a) is Gives
            ==> as_a_field((e.boxes)(a)->Gives_0)
}

/// Whether each element a list function looks at is one value, no time.
pub open spec fn elements_held(on: On) -> bool {
    forall|name: Text| #[trigger]
        on.cols.elements.contains_key(name) ==> {
            let element = on.cols.elements[name];
            &&& on.held.contains_key(element)
            &&& !(on.held[element] is List)
            &&& !(on.held[element] is Map)
            &&& !(on.held[element] is Time)
        }
}

/// The expressions of which this is proved here: comparisons, `-a`, fields, what is
/// written and boxes, and `+a` of one of them. Left to the proof of the
/// expressions (#5244), which states the same of each: chains, calls, names with points, `AND`, `OR`, `XOR`,
/// `NOT`, `IN` and `LIKE` (a condition's value, which the proof here could not unfold
/// within the solver's limits).
pub(in crate::spl) open spec fn done(of: plain::Expr) -> bool
    decreases of,
{
    match of.says {
        plain::Says::Compare(..) => true,
        plain::Says::Minus(_) => true,
        plain::Says::Plus(a) => done(*a),
        plain::Says::Name(name) => !name@.contains('.'),
        plain::Says::Field(_) => true,
        plain::Says::Number(_) => true,
        plain::Says::Text(_) => true,
        plain::Says::Macro(_) => true,
        plain::Says::Unread(..) => true,
        _ => false,
    }
}

// ---- The leaves
/// A condition's value, or nothing, is held by any column of one value.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_bool_held(v: Value)
    requires
        v is Bool || v is Missing,
    ensures
        can_hold(column(Kind::Text, false), v),
{
    assert(listed(v) == seq![v]);
}

/// What a field holds is what is known of it.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub(in crate::spl) proof fn lemma_field_held(on: On, name: Text)
    requires
        laid_out(on),
        elements_held(on),
    ensures
        can_hold(known_of(on.cols, name), field(on, name)),
{
    if on.cols.elements.contains_key(name) {
        let element = on.cols.elements[name];
        let v = on.held[element];
        assert(one(v) == v);
        assert(listed(v) == seq![v]);
    } else if name == "_time"@ && on.cols.clock is Own {
        let v = read(on, "$time"@);
        assert(is_time(v));
        assert(listed(v) == seq![v]);
    } else if super::super::is_arrival(on.cols, name) {
        let v = read(on, "$arrived"@);
        assert(listed(v) == seq![v]);
    } else {
        assert(place_of(on.cols, name) == super::super::column_of(name));
    }
}

/// Splunk's own answer, as a box gives it, is held by a column of which nothing is
/// known.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub(in crate::spl) proof fn lemma_answer_held(e: Env, name: Text, args: Seq<Value>)
    requires
        answers_as_splunk(e),
    ensures
        can_hold(anything(), one(answer(e, name, args))),
{
    let v = answer(e, name, args);
    if v is Missing {
        assert(one(v) == v);
    } else {
        let call = opentide_semantics::module::Opaque {
            name,
            args: Seq::empty(),
            reads: opentide_semantics::words::Depends::Args,
            repeats: opentide_semantics::words::Repeats::Always,
            on_failure: Some(opentide_semantics::words::OnFailure::Missing),
            holds: None,
        };
        let site = opentide_semantics::env::Site {
            run: opentide_semantics::env::RunId::Nth(0),
            way: Seq::empty(),
        };
        let ask = Ask { call, args, inputs: Seq::empty(), site };
        assert((e.boxes)(ask) is Gives);
        assert(as_a_field(v));
        match v {
            Value::List(items) => {
                if items.len() == 1 {
                    assert(listed(v)[0] == items[0]);
                    assert(one(items[0]) == items[0]);
                    assert(listed(items[0]) == seq![items[0]]);
                }
            },
            _ => {
                assert(listed(v) == seq![v]);
            },
        }
    }
}

/// A box that is no condition gives what Splunk answers.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_boxed_held(on: On, name: Text, args: Seq<Value>)
    requires
        answers_as_splunk(on.env),
    ensures
        can_hold(anything(), boxed(on, name, args, false).v),
{
    lemma_answer_held(on.env, name, args);
}

/// A number that is written is a number, or nothing.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_written_number(s: Text)
    ensures
        read_number(s) matches Some(v) ==> v is Int || v is Real,
{
}

/// A comparison gives true, false or nothing.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_compared(sign: plain::Sign, a: Made, b: Made)
    ensures
        compared(sign, a, b) is Bool || compared(sign, a, b) is Missing,
{
}

/// A number times -1 is a number, or nothing.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_negated(a: Made)
    ensures
        can_hold(column(Kind::Num, false), negated(a).v),
{
    match super::as_number(a) {
        Some(x) => {
            if super::operators::is_single(a) {
                assert(x is Int || x is Real);
                let r = computed(Operation::Multiply, x, Value::Int(-1));
                assert(r is Int || r is Real || r is Missing);
                assert(listed(r) == seq![r]);
            }
        },
        None => {},
    }
}

/// A comparison.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_holds_compare(on: On, of: plain::Expr)
    requires
        of.says is Compare,
    ensures
        can_hold(known(on.cols, of), value(on, of)),
{
    hide(super::typing::join_known);
    hide(super::typing::picked);
    hide(super::typing::either_column);
    hide(super::super::known_of);
    hide(super::macro_name);
    hide(super::macro_args);
    hide(super::unread_box);
    hide(super::read_values);
    hide(super::boxed);
    hide(super::name_made);
    hide(super::operators::negated);
    hide(super::element_name);
    hide(super::typing::checked);
    hide(super::typing::function_column);
    hide(super::call_of);
    hide(super::settled);
    hide(super::operators::chained);
    hide(super::parts_made);
    hide(compared);
    match of.says {
        plain::Says::Compare(sign, _, a, b) => {
            lemma_compared(sign, made(on, *a), made(on, *b));
        },
        _ => {},
    }
    lemma_bool_held(made(on, of).v);
}

/// `-a`: a number, or nothing.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_holds_minus(on: On, of: plain::Expr)
    requires
        of.says is Minus,
    ensures
        can_hold(known(on.cols, of), value(on, of)),
{
    hide(super::macro_name);
    hide(super::macro_args);
    hide(super::unread_box);
    hide(super::read_values);
    hide(super::boxed);
    hide(super::name_made);
    hide(super::element_name);
    hide(super::typing::checked);
    hide(super::typing::function_column);
    hide(super::call_of);
    hide(super::settled);
    hide(super::operators::chained);
    match of.says {
        plain::Says::Minus(a) => {
            lemma_negated(made(on, *a));
        },
        _ => {},
    }
}

/// A field, by its name.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_holds_field(on: On, of: plain::Expr)
    requires
        laid_out(on),
        elements_held(on),
        of.says is Field || (of.says matches plain::Says::Name(n) && !n@.contains('.')),
    ensures
        can_hold(known(on.cols, of), value(on, of)),
{
    hide(super::macro_name);
    hide(super::macro_args);
    hide(super::unread_box);
    hide(super::read_values);
    hide(super::boxed);
    hide(super::operators::negated);
    hide(super::element_name);
    hide(super::typing::checked);
    hide(super::typing::function_column);
    hide(super::call_of);
    hide(super::settled);
    hide(super::operators::chained);
    match of.says {
        plain::Says::Name(name) => {
            lemma_field_held(on, name@);
        },
        plain::Says::Field(name) => {
            lemma_field_held(on, name@);
        },
        _ => {},
    }
}

/// What is written.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_holds_written(on: On, of: plain::Expr)
    requires
        of.says is Number || of.says is Text,
    ensures
        can_hold(known(on.cols, of), value(on, of)),
{
    hide(super::macro_name);
    hide(super::macro_args);
    hide(super::unread_box);
    hide(super::read_values);
    hide(super::boxed);
    hide(super::name_made);
    hide(super::operators::negated);
    hide(super::element_name);
    hide(super::typing::checked);
    hide(super::typing::function_column);
    hide(super::call_of);
    hide(super::settled);
    hide(super::operators::chained);
    match of.says {
        plain::Says::Number(text) => {
            lemma_written_number(text@);
        },
        _ => {},
    }
    let v = made(on, of).v;
    assert(listed(v) == seq![v]);
}

/// A box of what no module says: what Splunk answers.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_holds_box(on: On, of: plain::Expr)
    requires
        answers_as_splunk(on.env),
        of.says is Macro || of.says is Unread,
    ensures
        can_hold(known(on.cols, of), value(on, of)),
{
    hide(super::name_made);
    hide(super::operators::negated);
    hide(super::element_name);
    hide(super::typing::checked);
    hide(super::typing::function_column);
    hide(super::call_of);
    hide(super::settled);
    hide(super::operators::chained);
    match of.says {
        plain::Says::Macro(called) => {
            lemma_boxed_held(on, super::macro_name(called), super::macro_args(on, called));
        },
        plain::Says::Unread(name, parts) => {
            let args = super::read_values(on, parts@, parts@.len());
            lemma_boxed_held(
                on,
                name@,
                if args.len() > 200 {
                    seq![super::super::whole_row(on)]
                } else {
                    args
                },
            );
        },
        _ => {},
    }
}

/// `+a` is `a`.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_plus(on: On, of: plain::Expr, a: plain::Expr)
    requires
        of.says matches plain::Says::Plus(x) && *x == a,
    ensures
        made(on, of) == made(on, a),
        known(on.cols, of) == known(on.cols, a),
        refused(on.cols, of) == refused(on.cols, a),
        done(of) == done(a),
{
    hide(super::call_of);
    hide(super::settled);
    hide(super::operators::chained);
}

/// What is known of an expression holds what it gives, in every row whose columns
/// hold what is known of them, where Splunk takes the expression and its own answers
/// are values Splunk has.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub(in crate::spl) proof fn lemma_known_holds(on: On, of: plain::Expr)
    requires
        laid_out(on),
        elements_held(on),
        answers_as_splunk(on.env),
        !refused(on.cols, of),
        done(of),
    ensures
        can_hold(known(on.cols, of), value(on, of)),
    decreases of,
{
    hide(made);
    hide(known);
    hide(refused);
    match of.says {
        plain::Says::Plus(a) => {
            lemma_plus(on, of, *a);
            lemma_known_holds(on, *a);
        },
        plain::Says::Minus(_) => lemma_holds_minus(on, of),
        plain::Says::Name(_) | plain::Says::Field(_) => lemma_holds_field(on, of),
        plain::Says::Number(_) | plain::Says::Text(_) => lemma_holds_written(on, of),
        plain::Says::Macro(_) | plain::Says::Unread(..) => lemma_holds_box(on, of),
        plain::Says::Compare(..) => lemma_holds_compare(on, of),
        _ => {},
    }
}

/// Some environment has both what `admits` asks of every module and Splunk's answers,
/// so the theorem above is not of no environment.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub proof fn lemma_splunk_answers_admitted(m: opentide_semantics::module::Module)
    ensures
        exists|e: Env| opentide_semantics::formed::admits(m, e) && #[trigger] answers_as_splunk(e),
{
    use opentide_semantics::formed::{admits, an_answer, blank, may_answer, must_agree};
    let e = Env {
        boxes: |a: Ask|
            if a.call.holds is None {
                Reply::Gives(Value::Missing)
            } else {
                Reply::Gives(an_answer(m, a.call.holds))
            },
        ..blank()
    };
    opentide_semantics::formed::lemma_some_environment_is_admitted(m);
    assert forall|holds: Option<Box<opentide_semantics::module::Predicate>>|
        holds is Some implies may_answer(m, holds, #[trigger] an_answer(m, holds)) by {
        if holds is Some {
            let p = holds->Some_0;
            if exists|v: Value| #[trigger]
                opentide_semantics::formed::vouched(opentide_semantics::formed::nowhere(m), *p, v) {
                let v = choose|v: Value| #[trigger]
                    opentide_semantics::formed::vouched(
                        opentide_semantics::formed::nowhere(m),
                        *p,
                        v,
                    );
                assert(may_answer(m, holds, v));
            } else {
                assert(may_answer(m, holds, Value::Missing));
            }
        }
    }
    assert(may_answer(m, None, Value::Missing));
    assert forall|a: Ask| #[trigger] (e.boxes)(a) is Gives implies may_answer(
        m,
        a.call.holds,
        (e.boxes)(a)->Gives_0,
    ) by {}
    assert forall|a: Ask, b: Ask| #![trigger (e.boxes)(a), (e.boxes)(b)] must_agree(a, b) implies (
    e.boxes)(a) == (e.boxes)(b) by {}
    assert(admits(m, e));
    assert forall|a: Ask|
        a.call.holds is None && #[trigger] (e.boxes)(a) is Gives implies as_a_field(
        (e.boxes)(a)->Gives_0,
    ) by {
        assert(listed(Value::Missing) == seq![Value::Missing]);
    }
    assert(admits(m, e) && answers_as_splunk(e));
}

} // verus!
