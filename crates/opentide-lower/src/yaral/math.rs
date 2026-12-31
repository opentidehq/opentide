//! Arithmetic, a negative value and `if` as values.
//!
//! What is proved: a chain, `-a` and `if` are worth what [`super::meaning`] says of
//! them, where their operands are proved. A chain that is longer or nests further than
//! our limits is a box, there as here.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, reads_lists, some_list, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{arithmetic, operand};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, lemma_one_is_settled, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Quotient, Whole};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Kind;
use opentide_yaral::reading::{Operator, Part};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::NEST;
#[cfg(verus_keep_ghost)]
use super::boxes::{box_value, lemma_box_value, lemma_grows_on, readable, simple};
#[cfg(verus_keep_ghost)]
use super::expr::{
    covered as value_covered, covered_truth, gives_truth, gives_value, lemma_placed_worth,
    lemma_same_ready, lemma_still, ready, test_ready, tests_at,
};
#[cfg(verus_keep_ghost)]
use super::fits::{fits, grows, lemma_fits_fewer, proved_in};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::fields::column_value;
#[cfg(verus_keep_ghost)]
use super::meaning::functions::call_value;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    applied, boxed_as, boxed_as_at, calculated, chain, chosen, counted, depth_limit, each_list,
    field_here, held, holds, is_boolean, leaf, nested, storeys, towers, value_in as meant,
};
#[cfg(verus_keep_ghost)]
use super::parts::{children, lemma_child_below};
use super::shape::{HIGH, OPERANDS, reached_under};
use super::{Ctx, Lowering};
#[cfg(verus_keep_ghost)]
use crate::called::{comes_out, lemma_call_worth, lemma_calls, made_call};
#[cfg(verus_keep_ghost)]
use crate::cql::terms::lemma_with_option;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each, plainly, says_function, says_term, terms_say};
#[cfg(verus_keep_ghost)]
use crate::told::algebra::lemma_choose_gives;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_constant_worth, worth};

/// The names of functions and options, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// The names of all functions, and of what divides.
#[cfg(verus_keep_ghost)]
macro_rules! names {
    () => {
        letters![
            "lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join"
            "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil"
            "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part"
            "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size"
            "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and"
            "bit_or" "bit_xor" "sin" "cos" "tan" "asin" "acos" "atan" "exp" "atan2" "type_of"
            "result" "real"
        ]
    };
}

verus! {

/// Whether [`Lowering::arithmetic`], [`Lowering::negated`] and
/// [`Lowering::conditional`] are proved of a part: where the value of each part right
/// under it is, and the test of an `if`.
pub(super) open spec fn covered(part: Part, depth: nat) -> bool
    decreases part, 1nat,
{
    match part.is {
        Kind::Math(..) | Kind::Minus(_) => forall|i: int|
            0 <= i < children(part).len() && is_smaller_than(children(part)[i], part)
                ==> value_covered(#[trigger] children(part)[i], depth + 1),
        Kind::If(_) => forall|i: int|
            0 <= i < children(part).len() && is_smaller_than(children(part)[i], part) ==> if i
                == 0 {
                covered_truth(#[trigger] children(part)[i], depth + 1)
            } else {
                value_covered(children(part)[i], depth + 1)
            },
        _ => false,
    }
}

/// The parts that this module lowers.
pub(super) open spec fn is_math(part: Part) -> bool {
    part.is is Math || part.is is Minus || part.is is If
}

/// Whether arithmetic or an `if` is a box: a chain past our limits, and an `if` that
/// has not two or three parts.
pub(super) open spec fn is_boxed(part: Part, depth: nat) -> bool {
    match part.is {
        Kind::Math(_, rest) => rest@.len() >= 40 || towers(part, depth),
        Kind::If(parts) => !(2 <= parts@.len() <= 3),
        _ => false,
    }
}

/// What these need beside what their parts need: a box is asked of all that the
/// meaning tells it.
pub(super) open spec fn box_ready(l: Lowering, ctx: Ctx, q: Asked, part: Part, depth: nat) -> bool {
    is_boxed(part, depth) ==> readable(l, ctx, q, part, false)
}

/// The function of an operator.
spec fn function_of(operator: Operator) -> means::Function {
    match operator {
        Operator::Add => means::Function::Add,
        Operator::Subtract => means::Function::Subtract,
        Operator::Multiply => means::Function::Multiply,
        Operator::Divide => means::Function::Divide { result: means::Choice::Set(Quotient::Real) },
        Operator::Modulo => means::Function::Modulo { result: means::Choice::Set(Whole::Truncate) },
    }
}

/// The name of that function.
spec fn name_of(operator: Operator) -> Seq<char> {
    match operator {
        Operator::Add => "add"@,
        Operator::Subtract => "subtract"@,
        Operator::Multiply => "multiply"@,
        Operator::Divide => "divide"@,
        Operator::Modulo => "modulo"@,
    }
}

/// An operator reads of each side no more than the operand it is.
proof fn lemma_applied_alike(operator: Operator, a: Value, b: Value)
    ensures
        applied(operator, a, b) == applied(operator, one(a), one(b)),
        operand(one(a)) is None || operand(one(b)) is None ==> applied(operator, a, b) is Missing,
{
    lemma_one_is_settled(a);
    lemma_one_is_settled(b);
    assert(operand(a) == operand(one(a)));
    assert(operand(b) == operand(one(b)));
}

/// The function of it gives what the operator does, of two values that are there.
#[verifier::spinoff_prover]
proof fn lemma_function_of(
    e: Env,
    operator: Operator,
    of: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        of.len() == 2,
    ensures
        function(e, function_of(operator), of, inner) == Ok::<Value, Stop>(
            applied(operator, of[0], of[1]),
        ),
{
    reveal(function);
    assert(taken(e, means::Choice::Set(Quotient::Real)) == Quotient::Real);
    assert(taken(e, means::Choice::Set(Whole::Truncate)) == Whole::Truncate);
}

/// And so does its call, of any two values.
#[verifier::spinoff_prover]
proof fn lemma_operator_comes(e: Env, operator: Operator, a: Value, b: Value)
    ensures
        comes_out(e, function_of(operator), seq![a, b], applied(operator, a, b)),
{
    let f = function_of(operator);
    let given = seq![a, b];
    let own = seq![one(a), one(b)];
    lemma_one_is_settled(a);
    lemma_one_is_settled(b);
    lemma_applied_alike(operator, a, b);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, given, false, inner) == Ok::<Value, Stop>(applied(operator, a, b)) by {
        reveal(call);
        assert(!reads_lists(f));
        assert(given.map_values(|v: Value| one(v)) =~= own);
        assert(own[0] == one(a) && own[1] == one(b));
        if some_missing(own) {
            assert(one(a) is Missing || one(b) is Missing);
        } else if some_list(own, 0) {
            assert(one(a) is List || one(b) is List);
        } else {
            lemma_function_of(e, operator, own, inner);
        }
    }
}

/// A call by the name of a sum, a difference or a product is one.
#[verifier::spinoff_prover]
proof fn lemma_plain_operator(operator: Operator, args: formal::Json, f: means::Function)
    requires
        !(operator is Divide) && !(operator is Modulo),
        says_function(call_json(name_of(operator), args), f),
    ensures
        f == function_of(operator),
{
    names!();
    reveal(says_function);
    reveal(form::function_form);
    lemma_calls(name_of(operator), args);
}

/// A step more of a chain is its operator more.
proof fn lemma_calculated_push(first: Value, rest: Seq<(Operator, Value)>, n: int)
    requires
        0 <= n < rest.len(),
    ensures
        calculated(first, rest.take(n + 1)) == applied(
            rest[n].0,
            calculated(first, rest.take(n)),
            rest[n].1,
        ),
{
    assert(rest.take(n + 1).drop_last() =~= rest.take(n));
}

/// What follows the first operand of a chain, each with its value.
spec fn steps_of(q: Asked, rest: Seq<(Operator, Part)>, below: nat) -> Seq<(Operator, Value)> {
    Seq::new(rest.len(), |i: int| (rest[i].0, meant(q, rest[i].1, below, None)))
}

/// The meaning of a part within the depth that is no test is that of its kind.
#[verifier::spinoff_prover]
proof fn lemma_leaf_meant(q: Asked, part: Part, depth: nat)
    requires
        depth < depth_limit(),
        !q.totals.dom().contains(part.at),
        !is_boolean(part.is),
    ensures
        meant(q, part, depth, None) == leaf(q, part, depth, None),
{
    hide(field_here);
    hide(call_value);
    hide(each_list);
    hide(nested);
    hide(column_value);
    hide(counted);
    hide(held);
    hide(boxed_as_at);
    hide(arithmetic);
    hide(towers);
    hide(calculated);
}

/// That of arithmetic is a chain's.
#[verifier::spinoff_prover]
proof fn lemma_chain_leaf(q: Asked, part: Part, depth: nat)
    requires
        part.is is Math,
    ensures
        leaf(q, part, depth, None) == chain(q, part, depth, None),
{
    hide(field_here);
    hide(call_value);
    hide(each_list);
    hide(nested);
    hide(column_value);
    hide(counted);
    hide(held);
    hide(boxed_as_at);
    hide(arithmetic);
    hide(towers);
    hide(calculated);
}

/// That of an `if` is what is chosen.
#[verifier::spinoff_prover]
proof fn lemma_chosen_leaf(q: Asked, part: Part, depth: nat)
    requires
        part.is is If,
    ensures
        leaf(q, part, depth, None) == chosen(q, part, depth, None),
{
    hide(field_here);
    hide(call_value);
    hide(each_list);
    hide(nested);
    hide(column_value);
    hide(counted);
    hide(held);
    hide(boxed_as_at);
    hide(arithmetic);
    hide(towers);
    hide(calculated);
}

/// Chains of the same operands and operators are one.
broadcast proof fn lemma_calculated_alike(
    first: Value,
    a: Seq<(Operator, Value)>,
    b: Seq<(Operator, Value)>,
)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> a[i] == b[i],
    ensures
        #[trigger] calculated(first, a) == #[trigger] calculated(first, b),
{
    assert(a =~= b);
}

/// The meaning of a chain within the limits.
#[verifier::spinoff_prover]
proof fn lemma_chain_meant(
    q: Asked,
    part: Part,
    first: Part,
    rest: Seq<(Operator, Part)>,
    depth: nat,
)
    requires
        part.is matches Kind::Math(one, more) && *one == first && more@ == rest,
        depth < depth_limit(),
        !q.totals.dom().contains(part.at),
        !is_boxed(part, depth),
    ensures
        meant(q, part, depth, None) == calculated(
            meant(q, first, depth + 1, None),
            steps_of(q, rest, depth + 1),
        ),
{
    hide(call_value);
    hide(field_here);
    hide(boxed_as_at);
    hide(arithmetic);
    hide(towers);
    broadcast use lemma_calculated_alike;

    lemma_leaf_meant(q, part, depth);
    lemma_chain_leaf(q, part, depth);
    let steps = steps_of(q, rest, depth + 1);
    assert(chain(q, part, depth, None) == calculated(meant(q, first, depth + 1, None), steps));
}

/// The meaning of an `if` of two or three parts.
#[verifier::spinoff_prover]
proof fn lemma_chosen_meant(q: Asked, part: Part, parts: Seq<Part>, depth: nat)
    requires
        part.is matches Kind::If(of) && of@ == parts,
        depth < depth_limit(),
        !q.totals.dom().contains(part.at),
        2 <= parts.len() <= 3,
    ensures
        meant(q, part, depth, None) == if holds(q, parts[0], depth + 1) {
            meant(q, parts[1], depth + 1, None)
        } else if parts.len() == 3 {
            meant(q, parts[2], depth + 1, None)
        } else {
            Value::Int(0)
        },
{
    hide(call_value);
    hide(field_here);
    hide(boxed_as_at);
    hide(arithmetic);
    lemma_leaf_meant(q, part, depth);
    lemma_chosen_leaf(q, part, depth);
}

/// The meaning of one that is a box.
#[verifier::spinoff_prover]
proof fn lemma_box_meant(q: Asked, part: Part, depth: nat)
    requires
        depth < depth_limit(),
        !q.totals.dom().contains(part.at),
        is_boxed(part, depth),
    ensures
        meant(q, part, depth, None) == boxed_as(q, box_name(part), part),
{
    hide(call_value);
    hide(field_here);
    hide(boxed_as);
    hide(arithmetic);
    hide(towers);
    lemma_leaf_meant(q, part, depth);
    if part.is is Math {
        lemma_chain_leaf(q, part, depth);
    } else {
        lemma_chosen_leaf(q, part, depth);
    }
}

/// The name of that box.
spec fn box_name(part: Part) -> Seq<char> {
    if part.is is Math && storeys(part) < 40 {
        "yaral.nesting"@
    } else {
        "yaral"@
    }
}

} // verus!

/// One operator of two terms.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, s: Scope, u: Value, v: Value|
            #![trigger worth(w, a, s, u), worth(w, b, s, v)]
            worth(w, a, s, u) && worth(w, b, s, v) ==> worth(w, r, s, applied(operator, u, v)),
)]
pub(super) fn operate(operator: Operator, a: Term, b: Term) -> Term {
    proof_decl! { let ghost (x, y) = (a, b); }
    let args = vec![a, b];
    proof_decl! { let ghost asked = args@; }
    let name = match operator {
        Operator::Add => "add",
        Operator::Subtract => "subtract",
        Operator::Multiply => "multiply",
        Operator::Divide => "divide",
        Operator::Modulo => "modulo",
    };
    let first = Term::call(name, args);
    proof_decl! { let ghost called = first; }
    let r = match operator {
        // A quotient is a float: `(2/1)` is how the page makes one.
        Operator::Divide => first.with("result", "real"),
        Operator::Modulo => first.with("result", "truncate"),
        _ => first,
    };
    proof! {
        let f = function_of(operator);
        assert(asked =~= seq![x, y]);
        assert(name@ == name_of(operator));
        lemma_operator_made(operator, called, r, asked);
        assert forall|w: World, s: Scope, u: Value, v: Value|
            #![trigger worth(w, x, s, u), worth(w, y, s, v)]
            worth(w, x, s, u) && worth(w, y, s, v) implies worth(w, r, s, applied(operator, u, v)) by {
            lemma_operator_comes(w.env, operator, u, v);
            lemma_call_worth(w, r, f, asked, s, seq![u, v], applied(operator, u, v));
        }
    }
    r
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// `if(a, b)` and `if(a, b, c)` as a value.
    #[verus_spec(r =>
        requires
            depth < NEST,
            expr.is matches Kind::If(of) && of@ == parts@,
        ensures
            covered(*expr, depth as nat) && simple(*expr) ==> gives_value(
                *old(self),
                *final(self),
                r,
                *expr,
                ctx,
                depth as nat,
            ),
        decreases *expr, 5nat,
    )]
    pub(super) fn conditional(
        &mut self,
        expr: &Part,
        parts: &[Part],
        ctx: Ctx,
        depth: u32,
    ) -> Term {
        let at = expr.at;
        if parts.len() < 2 || parts.len() > 3 {
            let r = self.boxed_term(expr, "yaral", Why::Unsupported, ctx);
            proof! { lemma_boxed_meant(*old(self), *self, r, "yaral"@, *expr, ctx, depth as nat); }
            return r;
        }
        proof! {
            assert(children(*expr) == parts@);
            lemma_child_below(*expr, 0);
            lemma_child_below(*expr, 1);
            if parts@.len() == 3 {
                lemma_child_below(*expr, 2);
            }
        }
        let when = self.truth(&parts[0], ctx, depth + 1);
        proof_decl! { let ghost (tested, first) = (when, *self); }
        let then = self.value(&parts[1], ctx, depth + 1);
        proof_decl! { let ghost (kept, second) = (then, *self); }
        let otherwise = if parts.len() == 3 {
            self.value(&parts[2], ctx, depth + 1)
        } else {
            // The default is the zero value: 0 for a number.
            self.zero_at(at)
        };
        proof_decl! { let ghost other = otherwise; }
        let made = Term::choose(vec![(when, then)], Some(otherwise));
        proof_decl! { let ghost bare = made; }
        let r = made.at(self.session.place(at), self.session.via());
        proof! {
            if covered(*expr, depth as nat) && proved_in(*old(self)) {
                let below = depth as nat + 1;
                assert(covered_truth(children(*expr)[0], below));
                assert(value_covered(children(*expr)[1], below));
                lemma_still(*self);
                if parts@.len() == 3 {
                    assert(value_covered(children(*expr)[2], below));
                }
                lemma_choice_gives(
                    (*old(self), first, second, *self),
                    (tested, kept, other),
                    bare,
                    r,
                    *expr,
                    parts@,
                    ctx,
                    depth as nat,
                );
            }
        }
        r
    }

    /// The number zero, written at a place.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Int(0)),
    )]
    fn zero_at(&self, at: ByteSpan) -> Term {
        let made = Term::constant(Constant::Int(0));
        proof_decl! { let ghost bare = made; }
        let r = made.at(self.session.place(at), self.session.via());
        proof! {
            assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Int(0)) by {
                lemma_constant_worth(w, Constant::Int(0), bare, s);
                lemma_placed_worth(w, r, bare, s, Value::Int(0));
            }
        }
        r
    }

    /// One operator of two terms.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|w: World, s: Scope, u: Value, v: Value|
                #![trigger worth(w, a, s, u), worth(w, b, s, v)]
                worth(w, a, s, u) && worth(w, b, s, v) ==> worth(w, r, s, applied(operator, u, v)),
    )]
    fn operated(&self, operator: Operator, a: Term, b: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost (x, y) = (a, b); }
        let made = operate(operator, a, b);
        proof_decl! { let ghost bare = made; }
        let r = made.at(self.session.place(at), self.session.via());
        proof! {
            assert forall|w: World, s: Scope, u: Value, v: Value|
                #![trigger worth(w, x, s, u), worth(w, y, s, v)]
                worth(w, x, s, u) && worth(w, y, s, v) implies worth(w, r, s, applied(operator, u, v)) by {
                lemma_placed_worth(w, r, bare, s, applied(operator, u, v));
            }
        }
        r
    }

    /// `-a`: nothing less it.
    #[verus_spec(r =>
        requires
            depth < NEST,
            expr.is matches Kind::Minus(inner) && *inner == *of,
        ensures
            covered(*expr, depth as nat) ==> gives_value(
                *old(self),
                *final(self),
                r,
                *expr,
                ctx,
                depth as nat,
            ),
        decreases *expr, 5nat,
    )]
    pub(super) fn negated(&mut self, expr: &Part, of: &Part, ctx: Ctx, depth: u32) -> Term {
        let at = expr.at;
        proof! {
            lemma_child_below(*expr, 0);
            assert(children(*expr)[0] == *of);
        }
        let of = self.value(of, ctx, depth + 1);
        proof_decl! { let ghost less = of; }
        let nothing = self.zero_at(at);
        proof_decl! { let ghost zero = nothing; }
        let r = self.operated(Operator::Subtract, nothing, of, at);
        proof! {
            if covered(*expr, depth as nat) && proved_in(*old(self)) {
                let below = depth as nat + 1;
                let part = children(*expr)[0];
                assert(value_covered(part, below));
                assert forall|q: Asked, w: World, s: Scope|
                    #![trigger fits(*self, ctx, q, w, s), meant(q, *expr, depth as nat, None)]
                    fits(*self, ctx, q, w, s) && ready(*old(self), ctx, q, *expr, depth as nat)
                        implies worth(w, r, s, meant(q, *expr, depth as nat, None)) by {
                    assert(ready(*old(self), ctx, q, part, below));
                    let v = meant(q, part, below, None);
                    assert(worth(w, less, s, v));
                    assert(worth(w, zero, s, Value::Int(0)));
                    assert(meant(q, *expr, depth as nat, None) == applied(
                        Operator::Subtract,
                        Value::Int(0),
                        v,
                    ));
                }
            }
        }
        r
    }

    /// A chain of arithmetic as a value.
    #[verus_spec(r =>
        requires
            depth < NEST,
            expr.is matches Kind::Math(one, more) && *one == *first && more@ == rest@,
        ensures
            covered(*expr, depth as nat) && simple(*expr) ==> gives_value(
                *old(self),
                *final(self),
                r,
                *expr,
                ctx,
                depth as nat,
            ),
        decreases *expr, 5nat,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "most of it is the proof")
    )]
    pub(super) fn arithmetic(
        &mut self,
        expr: &Part,
        first: &Part,
        rest: &[(Operator, Part)],
        ctx: Ctx,
        depth: u32,
    ) -> Term {
        let at = expr.at;
        if rest.len() >= OPERANDS {
            let r = self.boxed_term(expr, "yaral", Why::Unsupported, ctx);
            proof! { lemma_boxed_meant(*old(self), *self, r, "yaral"@, *expr, ctx, depth as nat); }
            return r;
        }
        if rest.len() + reached_under(expr, depth) > HIGH {
            let r = self.boxed_term(expr, "yaral.nesting", Why::Unsupported, ctx);
            proof! {
                lemma_boxed_meant(*old(self), *self, r, "yaral.nesting"@, *expr, ctx, depth as nat);
            }
            return r;
        }
        proof_decl! {
            let ghost was = *self;
            let ghost below = depth as nat + 1;
            let ghost all = covered(*expr, depth as nat) && proved_in(was);
        }
        proof! {
            lemma_child_below(*expr, 0);
            assert(children(*expr)[0] == *first);
            if all {
                assert(value_covered(children(*expr)[0], below));
            }
        }
        let mut made = self.value(first, ctx, depth + 1);
        proof! {
            assert forall|q: Asked| calculated(
                meant(q, *first, below, None),
                #[trigger] steps_of(q, rest@, below).take(0),
            ) == meant(q, *first, below, None) by {}
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                depth < NEST,
                below == depth as nat + 1,
                expr.is matches Kind::Math(one, more) && *one == *first && more@ == rest@,
                i <= rest@.len(),
                all ==> covered(*expr, depth as nat) && proved_in(was) && grows(was, *self) && plainly(
                    made.formal(),
                ),
                all ==> forall|q: Asked, w: World, s: Scope|
                    #![trigger fits(*self, ctx, q, w, s), meant(q, *first, below, None)]
                    fits(*self, ctx, q, w, s) && ready(was, ctx, q, *expr, depth as nat) ==> worth(
                        w,
                        made,
                        s,
                        calculated(
                            meant(q, *first, below, None),
                            steps_of(q, rest@, below).take(i as int),
                        ),
                    ),
            decreases rest@.len() - i,
        ))]
        while i < rest.len() {
            proof_decl! { let ghost (before, carried) = (*self, made); }
            proof! {
                lemma_child_below(*expr, i + 1);
                assert(children(*expr)[i + 1] == rest@[i as int].1);
                if all {
                    assert(value_covered(children(*expr)[i + 1], below));
                }
            }
            let part = self.value(&rest[i].1, ctx, depth + 1);
            proof_decl! { let ghost next = part; }
            made = self.operated(rest[i].0, made, part, at);
            proof! {
                if all {
                    lemma_grows_on(was, before, *self);
                    assert forall|q: Asked, w: World, s: Scope|
                        #![trigger fits(*self, ctx, q, w, s), meant(q, *first, below, None)]
                        fits(*self, ctx, q, w, s) && ready(was, ctx, q, *expr, depth as nat)
                            implies worth(
                        w,
                        made,
                        s,
                        calculated(
                            meant(q, *first, below, None),
                            steps_of(q, rest@, below).take(i + 1),
                        ),
                    ) by {
                        let steps = steps_of(q, rest@, below);
                        lemma_fits_fewer(before, *self, ctx, q, w, s);
                        assert(ready(was, ctx, q, children(*expr)[i + 1], below));
                        lemma_same_ready(was, before, ctx, q, rest@[i as int].1, below);
                        assert(worth(w, next, s, meant(q, rest@[i as int].1, below, None)));
                        assert(worth(w, carried, s, calculated(meant(q, *first, below, None), steps.take(i as int))));
                        lemma_calculated_push(meant(q, *first, below, None), steps, i as int);
                    }
                }
            }
            i += 1;
        }
        proof! {
            if all {
                assert forall|q: Asked, w: World, s: Scope|
                    #![trigger fits(*self, ctx, q, w, s), meant(q, *expr, depth as nat, None)]
                    fits(*self, ctx, q, w, s) && ready(was, ctx, q, *expr, depth as nat)
                        implies worth(w, made, s, meant(q, *expr, depth as nat, None)) by {
                    let steps = steps_of(q, rest@, below);
                    assert(steps.take(rest@.len() as int) =~= steps);
                    lemma_chain_meant(q, *expr, *first, rest@, depth as nat);
                }
            }
        }
        made
    }
}

verus! {

/// Arithmetic or an `if` that is a box is worth what the meaning's box answers.
proof fn lemma_boxed_meant(
    was: Lowering,
    is: Lowering,
    r: Term,
    name: Seq<char>,
    part: Part,
    ctx: Ctx,
    depth: nat,
)
    requires
        depth < depth_limit(),
        is_boxed(part, depth),
        name == box_name(part),
        plainly(r.formal()),
        simple(part) ==> grows(was, is),
        forall|q: Asked, w: World, s: Scope|
            #![trigger fits(is, ctx, q, w, s), box_value(q, name, part, false)]
            fits(is, ctx, q, w, s) && simple(part) && readable(was, ctx, q, part, false) ==> worth(
                w,
                r,
                s,
                box_value(q, name, part, false),
            ),
    ensures
        simple(part) ==> gives_value(was, is, r, part, ctx, depth),
{
    if simple(part) {
        assert forall|q: Asked, w: World, s: Scope|
            #![trigger fits(is, ctx, q, w, s), meant(q, part, depth, None)]
            fits(is, ctx, q, w, s) && ready(was, ctx, q, part, depth) implies worth(
            w,
            r,
            s,
            meant(q, part, depth, None),
        ) by {
            lemma_box_value(q, name, part, false);
            lemma_box_meant(q, part, depth);
            assert(worth(w, r, s, box_value(q, name, part, false)));
        }
    }
}

/// An `if` made of its test and its values gives what the meaning says; `states` are
/// the lowering before them, after the test, after the first value and at the end.
#[verifier::spinoff_prover]
proof fn lemma_choice_gives(
    states: (Lowering, Lowering, Lowering, Lowering),
    made: (crate::form::Predicate, Term, Term),
    bare: Term,
    r: Term,
    part: Part,
    parts: Seq<Part>,
    ctx: Ctx,
    depth: nat,
)
    requires
        part.is matches Kind::If(of) && of@ == parts,
        2 <= parts.len() <= 3,
        depth < depth_limit(),
        proved_in(states.0),
        gives_truth(states.0, states.1, made.0, parts[0], ctx, depth + 1),
        gives_value(states.1, states.2, made.1, parts[1], ctx, depth + 1),
        if parts.len() == 3 {
            gives_value(states.2, states.3, made.2, parts[2], ctx, depth + 1)
        } else {
            &&& grows(states.2, states.3)
            &&& forall|w: World, s: Scope| #[trigger] worth(w, made.2, s, Value::Int(0))
        },
        crate::made::dressed(r.formal(), bare.formal()),
        crate::made::plainly(bare.formal()),
        forall|x: means::Term| #[trigger]
            says_term(bare.formal(), x) ==> (x matches means::Term::Choose(ps, o)
                && crate::made::cases_say(seq![(made.0, made.1)], ps) && (o matches Some(y)
                && says_term(made.2.formal(), *y))),
    ensures
        gives_value(states.0, states.3, r, part, ctx, depth),
{
    hide(meant);
    hide(holds);
    hide(fits);
    let (was, first, second, is) = states;
    let below = depth + 1;
    lemma_grows_on(first, second, is);
    lemma_grows_on(was, first, second);
    lemma_grows_on(was, first, is);
    crate::made::lemma_dressed_plainly(r.formal(), bare.formal());
    assert forall|q: Asked, w: World, s: Scope|
        #![trigger fits(is, ctx, q, w, s), meant(q, part, depth, None)]
        fits(is, ctx, q, w, s) && ready(was, ctx, q, part, depth) implies worth(
        w,
        r,
        s,
        meant(q, part, depth, None),
    ) by {
        lemma_fits_fewer(first, is, ctx, q, w, s);
        lemma_fits_fewer(second, is, ctx, q, w, s);
        assert forall|i: int| 1 <= i < parts.len() implies ready(
            was,
            ctx,
            q,
            #[trigger] parts[i],
            below,
        ) by {
            lemma_child_below(part, i);
            assert(!tests_at(part, i));
            assert(ready(was, ctx, q, children(part)[i], below));
        }
        lemma_child_below(part, 0);
        assert(tests_at(part, 0));
        assert(children(part)[0] == parts[0]);
        lemma_same_ready(was, first, ctx, q, parts[1], below);
        let so = holds(q, parts[0], below);
        let yes = meant(q, parts[1], below, None);
        let no = if parts.len() == 3 {
            meant(q, parts[2], below, None)
        } else {
            Value::Int(0)
        };
        if parts.len() == 3 {
            lemma_same_ready(was, second, ctx, q, parts[2], below);
        }
        assert(test_ready(was, ctx, q, parts[0], below));
        assert(crate::told::true_when(w, made.0, s, so));
        assert(worth(w, made.1, s, yes));
        assert(worth(w, made.2, s, no));
        let v = if so {
            yes
        } else {
            no
        };
        lemma_choice_worth(w, bare, made.0, made.1, made.2, s, so, yes, no);
        lemma_placed_worth(w, r, bare, s, v);
        lemma_chosen_meant(q, part, parts, depth);
    }
}

/// A choice of two terms by a test is worth the one that the test tells.
proof fn lemma_choice_worth(
    w: World,
    r: Term,
    when: crate::form::Predicate,
    then: Term,
    otherwise: Term,
    s: Scope,
    so: bool,
    yes: Value,
    no: Value,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Choose(ps, o)
                && crate::made::cases_say(seq![(when, then)], ps) && (o matches Some(y)
                && says_term(otherwise.formal(), *y))),
        crate::told::true_when(w, when, s, so),
        worth(w, then, s, yes),
        worth(w, otherwise, s, no),
    ensures
        worth(
            w,
            r,
            s,
            if so {
                yes
            } else {
                no
            },
        ),
{
    let v = if so {
        yes
    } else {
        no
    };
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, v) by {
        let ps = x->Choose_0;
        assert(seq![(when, then)][0] == (when, then));
        lemma_choose_gives(
            w,
            ps,
            x->Choose_1,
            s,
            if so {
                0
            } else {
                1
            },
            seq![so],
            v,
        );
    }
}

/// A call by an operator's name, with what a division gives, is of its function.
#[verifier::spinoff_prover]
proof fn lemma_operator_made(operator: Operator, first: Term, r: Term, args: Seq<Term>)
    requires
        first.formal() == call_json(name_of(operator), each(args)),
        forall|x: means::Term| #[trigger]
            says_term(first.formal(), x) ==> (x matches means::Term::Call(f, xs, false)
                && terms_say(each(args), xs) && says_function(
                call_json(name_of(operator), each(args)),
                f,
            )),
        match operator {
            Operator::Divide => crate::made::put_in(
                first.formal(),
                "result"@,
                formal::Json::Str("real"@),
                r.formal(),
            ),
            Operator::Modulo => crate::made::put_in(
                first.formal(),
                "result"@,
                formal::Json::Str("truncate"@),
                r.formal(),
            ),
            _ => r == first,
        },
    ensures
        made_call(r, function_of(operator), args),
        crate::made::plainly(first.formal()) ==> crate::made::plainly(r.formal()),
{
    names!();
    letters!["row" "call" "args" "field" "const"];
    lemma_calls(name_of(operator), each(args));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == function_of(operator) && terms_say(
        each(args),
        xs,
    )) by {
        if operator is Divide || operator is Modulo {
            let word = if operator is Divide {
                "real"@
            } else {
                "truncate"@
            };
            let deep = lemma_with_option(
                first,
                r,
                name_of(operator),
                args,
                "result"@,
                formal::Json::Str(word),
                x,
            );
            reveal(form::function_form);
            reveal(form::divide_form);
            reveal(form::modulo_form);
            if operator is Divide {
                opentide_semantics::alike::lemma_word(Quotient::Real, formal::Json::Str(word));
            } else {
                opentide_semantics::alike::lemma_word(Whole::Truncate, formal::Json::Str(word));
            }
        } else {
            lemma_plain_operator(operator, each(args), x->Call_0);
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::HIGH;

    /// The module of a rule whose event has a value over 3, as JSON text.
    fn module(value: &str) -> String {
        let rule = format!(
            "rule r {{ events: $e.metadata.event_type = \"A\" {value} > 3 condition: $e }}"
        );
        super::super::lower(&rule).expect("lowered").module.write()
    }

    /// A value and so many operators after it.
    fn chain(first: &str, operators: usize) -> String {
        format!("{first}{}", " + 1".repeat(operators))
    }

    #[test]
    fn a_chain_is_a_box_from_the_operator_past_each_limit() {
        let port = "$e.principal.port";
        assert!(!module(&chain(port, 21)).contains("\"box\""));
        for (operators, name) in [
            (22, "yaral.nesting"),
            (39, "yaral.nesting"),
            (40, "yaral"),
            (41, "yaral"),
        ] {
            let made = module(&chain(port, operators));
            assert!(made.contains(&format!("\"box\":\"{name}\"")), "{made}");
            assert!(!made.contains("\"call\":\"add\""), "{made}");
        }
    }

    #[test]
    fn what_stands_in_a_chain_takes_of_its_room() {
        for (inside, most) in [
            // a call is as many terms as its function makes, and its argument one
            ("math.abs($e.principal.port)", 19),
            // a choice, the test in it and the field in that
            ("if($e.principal.port > 1, 1, 2)", 19),
            // a longer chain in it takes the most
            ("math.abs($e.principal.port + 1 + 1 + 1)", 16),
        ] {
            assert!(
                !module(&chain(inside, most)).contains("\"box\""),
                "{inside}"
            );
            let made = module(&chain(inside, most + 1));
            assert!(made.contains("\"box\":\"yaral.nesting\""), "{made}");
        }
    }

    /// The value of an outcome in the module of a rule, as JSON text.
    fn outcome(value: &str) -> String {
        let rule = format!(
            "rule r {{ events: $e.principal.hostname = $h match: $h over 5m \
             outcome: $s = {value} condition: $e }}"
        );
        super::super::lower(&rule).expect("lowered").module.write()
    }

    #[test]
    fn a_long_score_of_aggregates_is_lowered() {
        // What an aggregate goes over is in the group, and takes no room in the chain.
        let score = "sum(if($e.principal.port = 22, 1, 0))";
        let long = chain("if($e.principal.port > 1, 1, 2)", 15);
        let matched = "if(re.regex($e.principal.hostname, `a`), 1, 0)";
        assert!(!module(&chain(matched, 19)).contains("\"box\""));
        assert!(module(&chain(matched, 20)).contains("\"box\":\"yaral.nesting\""));
        // A test as a side of a comparison is settled to a value: one term more.
        let compared = "if(re.regex($e.principal.hostname, `a`) = true, 1, 0)";
        assert!(!module(&chain(compared, 16)).contains("\"box\""));
        assert!(module(&chain(compared, 17)).contains("\"box\":\"yaral.nesting\""));
        for value in [
            chain(score, 18),
            chain(score, 20),
            format!("max({long}) + count($e.principal.ip)"),
            chain(&format!("max({long})"), 12),
        ] {
            let made = outcome(&value);
            assert!(!made.contains("\"box\""), "{value}: {made}");
        }
        assert!(outcome(&chain(score, 21)).contains("\"box\":\"yaral.nesting\""));
    }

    #[test]
    fn a_function_makes_no_more_terms_than_it_is_counted_for() {
        let (text, number) = ("$e.principal.hostname", "$e.principal.port");
        let list = "$e.principal.ip";
        for call in [
            format!("arrays.contains({list}, \"a\")"),
            format!("arrays.index_to_float({list}, 0)"),
            format!("arrays.index_to_int({list}, 0)"),
            format!("arrays.index_to_str({list}, 0)"),
            format!("arrays.join_string({list}, \",\")"),
            format!("arrays.length({list})"),
            "arrays.length($e.about.ip)".to_owned(),
            format!("arrays.max({list})"),
            format!("arrays.min({list})"),
            format!("arrays.min({list}, true)"),
            format!("arrays.size({list})"),
            format!("cast.as_bool({text})"),
            format!("cast.as_float({text})"),
            format!("cast.as_int({text})"),
            format!("cast.as_string({number})"),
            format!("cast.as_string({number}, {text})"),
            format!("hash.sha256({text})"),
            format!("math.abs({number})"),
            format!("math.ceil({number})"),
            format!("math.floor({number})"),
            format!("math.is_increasing({number}, 2, 3)"),
            format!("math.log({number})"),
            format!("math.pow({number}, 2)"),
            format!("math.round({number})"),
            format!("math.round({number}, 2)"),
            format!("math.sqrt({number})"),
            format!("net.ip_in_range_cidr({text}, \"10.0.0.0/8\")"),
            format!("re.capture({text}, `a(b)`)"),
            format!("re.capture_all({text}, `a(b)`)"),
            format!("re.regex({text}, `a`)"),
            format!("re.replace({text}, `a`, \"b\")"),
            format!("strings.base64_decode({text})"),
            format!("strings.coalesce({text}, \"a\")"),
            format!("strings.concat({text}, {number})"),
            format!("strings.contains({text}, \"a\")"),
            format!("strings.count_substrings({text}, \"a\")"),
            format!("strings.ends_with({text}, \"a\")"),
            format!("strings.length({text})"),
            format!("strings.reverse({text})"),
            format!("strings.split({text})"),
            format!("strings.split({text}, \"\")"),
            format!("strings.split({text}, \":\")"),
            format!("strings.starts_with({text}, \"a\")"),
            format!("strings.to_lower({text})"),
            format!("strings.to_upper({text})"),
            format!("strings.trim({text}, \"a\")"),
            format!("strings.ltrim({text}, \"\")"),
            format!("strings.rtrim({text}, \"a\")"),
            format!("strings.url_decode({text})"),
            format!("timestamp.as_unix_seconds({text})"),
            "timestamp.current_seconds()".to_owned(),
            format!("timestamp.get_date({number})"),
            format!("timestamp.get_day_of_week({number})"),
            format!("timestamp.get_hour({number})"),
            format!("timestamp.get_minute({number})"),
            format!("timestamp.get_timestamp({number}, \"WEEK\")"),
            format!("timestamp.get_week({number})"),
            format!("if(arrays.contains({list}, \"a\"), 1)"),
            format!("if(cast.as_bool({text}) or {number} = 1, 1)"),
            format!("if(math.is_increasing({number}, 2, 3), 1)"),
            format!("if(net.ip_in_range_cidr({text}, \"10.0.0.0/8\"), 1)"),
            format!("if(not re.regex({text}, `a`), 1)"),
            format!("if({text} != \"a\", 1)"),
            format!("if({text} = /a/ nocase, 1)"),
            format!("if({text} in %names, 1)"),
            format!("if({text} in regex %names, 1)"),
            format!("if({text} in cidr %nets, 1)"),
            format!("if({text} in %names nocase, 1)"),
            format!("if({text} in %table.column, 1)"),
            format!("if({text} in regex %table.column, 1)"),
            format!("if(not {text} in %names, 1)"),
            format!("if({text} = \"a\" and {number} = 1, 1)"),
            format!("if(strings.contains({text}, \"a\"), 1)"),
            format!("if(strings.contains({text}, \"a\") = true, 1)"),
            format!("if(strings.ends_with({text}, \"a\") and {number} = 1, 1)"),
            format!("if(strings.starts_with({text}, \"a\"), 1)"),
        ] {
            // The longest chain that is lowered has terms for as many operators as the
            // call leaves room for: one more is a box, and none stands higher than `HIGH`.
            let most = (0..=HIGH)
                .rev()
                .find(|n| !module(&chain(&call, *n)).contains("yaral.nesting"))
                .expect("a call alone is lowered");
            let made = module(&chain(&call, most));
            assert!(made.contains("\"call\":\"add\""), "{call}: {made}");
            let above = made
                .match_indices("\"where\":")
                .filter_map(|(from, _)| made.get(from..).map(tallest))
                .max()
                .expect("a filter");
            // The test over 3 stands above the chain.
            assert!(above <= HIGH + 1, "{call}: {above} at {most} operators");
        }
    }

    /// How many objects stand above one another in the value that a text begins with.
    fn tallest(json: &str) -> usize {
        let (mut open, mut most, mut text, mut escaped) = (0_usize, 0, false, false);
        for c in json.chars() {
            match c {
                _ if escaped => escaped = false,
                '\\' if text => escaped = true,
                '"' => text = !text,
                '{' if !text => {
                    open += 1;
                    most = most.max(open);
                }
                '}' if !text => {
                    open = open.saturating_sub(1);
                    if open == 0 {
                        break;
                    }
                }
                _ => {}
            }
        }
        most
    }

    #[test]
    fn a_box_in_a_chain_takes_one_term_whatever_is_in_it() {
        let long = chain("$e.principal.port", 30);
        let made = module(&format!("math.abs({long}) + 1"));
        assert_eq!(
            made.matches("\"box\":\"yaral.nesting\"").count(),
            1,
            "{made}"
        );
        assert_eq!(made.matches("\"call\":\"add\"").count(), 1, "{made}");
    }

    #[test]
    fn an_if_without_an_else_is_zero() {
        let made = module("if($e.principal.port > 1, 5)");
        assert!(made.contains("\"else\":{\"const\":0"), "{made}");
    }
}
