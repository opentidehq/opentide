//! The proofs of ES|QL's chains of operators: what the term of a step is worth,
//! and that it is what `meaning` says of the step.
//!
//! Only ghost code: a normal build has none of it.

use opentide_esql::reading::{Call, Expr, Says, Sign};
use opentide_semantics::canonical::get;
use opentide_semantics::env::{Env, Fate, Scope, Stop};
use opentide_semantics::function::{call, function};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::meaning::{pred, term};
use opentide_semantics::module as means;
use opentide_semantics::number::{Operation, RealFunction, arithmetic, divide, real_call};
use opentide_semantics::test::compare;
use opentide_semantics::truth::{Truth, all};
use opentide_semantics::value::{Key, Text, Value, key, one, two_to};
use opentide_semantics::words::Case;
use opentide_semantics::words::{Quotient, Word};
use vstd::prelude::*;

use super::arithmetic::narrowed;
use super::arithmetic::{side_name, undecided_names};
use super::compared_proof::{compared_any, compared_to, lemma_any_one, lemma_same_worth, unlisted};
use super::dates_proof::{lemma_divide_call, lemma_subtract_call};
use super::expr::open_name;
use super::expr::{Lower, Stands};
use super::expr_proof::{chain_so_far, lemma_same_chain};
use super::fits::{
    agrees_chain, agrees_chain_types, agrees_range, agrees_read, calendar, calls, chain_step,
    cols_of, column_in, const_of, covered, everywhere, filled_row, fits, gives_chain, gives_expr,
    holds_values, int_of, keeps, lowered_sum, of_32_bits, proved, rest_row, rows_hold, shaped,
    spans, steady, step_at, typed, uncomputed, unnarrowed, waits, whole_or_none, worth_of,
    written_only,
};
use super::meaning::{self, Asked};
use super::once::{held_as, holding, lemma_held, once_name, premises};
use super::texts_proof::{function_names, lemma_add_call, lemma_one_option};
use super::texts_proof::{
    lemma_argument, lemma_call_value, lemma_covered_call, lemma_shaped_call, lemma_whole_value,
};
use super::value::Length;
use super::value::{Ty, Val};
use crate::called::{comes_out, lemma_call_worth, made_call};
use crate::called::{lemma_called, lemma_calls};
use crate::form::{Boxed, Constant, Predicate, Term, Unknown, Value as _};
use crate::made::{
    call_json, each, lemma_under, plainly, put_in, says_function, says_term, terms_say,
};
use crate::made::{cases_say, each_says, says, term_opens};
use crate::told::exact::{comes_to, lemma_all_only, lemma_only_tells, only};
use crate::told::filled::{elsewhere, stays_worth};
use crate::told::second;
use crate::told::value_in;
use crate::told::worth;
use crate::told::{alike, gives, plain, tells};
use opentide_semantics::spelled::lemma_open_term;

verus! {

/// Whether the first operand of a chain is this expression.
pub(super) open spec fn chain_first(of: Expr, first: Expr) -> bool {
    of.says matches Says::Chain(f, _) && *f == first
}

/// What a term that a step makes says of itself: a term of a plain draft that is
/// neither a constant, a column nor a predicate.
pub(super) open spec fn bare_term(r: Term) -> bool {
    &&& plainly(r.formal())
    &&& get(r.formal(), "const"@) is None
    &&& get(r.formal(), "field"@) is None
    &&& get(r.formal(), "bool"@) is None
}

/// The contract of one step of a chain: where the chain has the step `m`, its
/// first operand and no operand that waits, and what came before is what
/// `gives_chain` says, the value after it is what the chain has after `m + 1`
/// steps.
pub(super) open spec fn steps(
    before: Lower<'_>,
    left: Val,
    first: Expr,
    operator: Sign,
    right: Expr,
    r: Val,
    stands: Stands,
) -> bool {
    forall|e: Expr, m: int| #[trigger]
        chain_step(e, m, operator, right) && chain_first(e, first) && proved(e) && gives_chain(
            before,
            left,
            e,
            m,
            stands,
        ) ==> gives_chain(before, r, e, m + 1, stands) && bare_term(r.term)
}

/// The operation that the sign of a sum, a difference or a product is.
pub(super) open spec fn operation_of(sign: Sign) -> Operation {
    match sign {
        Sign::Minus => Operation::Subtract,
        Sign::Times => Operation::Multiply,
        _ => Operation::Add,
    }
}

/// The function that the sign of a sum, a difference or a product is.
pub(super) open spec fn function_of(sign: Sign) -> means::Function {
    match sign {
        Sign::Minus => means::Function::Subtract,
        Sign::Times => means::Function::Multiply,
        _ => means::Function::Add,
    }
}

/// Whether a sign is that of a sum, a difference or a product.
pub(super) open spec fn is_plain(sign: Sign) -> bool {
    sign is Plus || sign is Minus || sign is Times
}

/// Whether the lowering reads an expression as an `unsigned_long`.
pub(super) open spec fn lowered_unsigned(of: Expr) -> bool
    decreases of,
{
    match of.says {
        Says::Call(c) => c.name@ == "to_unsigned_long"@ || c.name@ == "to_ulong"@ || c.name@
            == "to_ul"@,
        Says::Cast(_, to) => to@ == "unsigned_long"@,
        Says::Chain(first, _) => lowered_unsigned(*first),
        _ => false,
    }
}

/// Whether a chain of operators is not proved yet: one of its operands is an
/// `unsigned_long`, which differences leave null below zero.
pub(super) open spec fn waits_chain(of: Expr) -> bool {
    of.says matches Says::Chain(first, rest) && (meaning::written_unsigned(*first)
        || lowered_unsigned(*first) || exists|i: int|
        0 <= i < rest@.len() && (meaning::written_unsigned((#[trigger] rest@[i]).1)
            || lowered_unsigned(rest@[i].1)))
}

/// A list of one value, read as that value, is read so once.
pub(super) proof fn lemma_one_idempotent(v: Value)
    ensures
        one(one(v)) == one(v),
    decreases v,
{
    if v is List && v->List_0.len() == 1 {
        lemma_one_idempotent(v->List_0[0]);
    }
}

/// A value that is no number gives no arithmetic: the operand of a missing value or of
/// a list that is not of one is none.
pub(super) proof fn lemma_no_operand(v: Value)
    requires
        one(v) is Missing || one(v) is List,
    ensures
        opentide_semantics::number::operand(v) is None,
{
    lemma_one_idempotent(v);
}

/// A missing value, or a list that has not one value, gives no arithmetic.
pub(super) proof fn lemma_arithmetic_missing(op: Operation, a: Value, b: Value)
    requires
        one(a) is Missing || one(a) is List || one(b) is Missing || one(b) is List,
    ensures
        arithmetic(op, one(a), one(b)) is Missing,
{
    let (x, y) = (one(a), one(b));
    lemma_one_idempotent(a);
    lemma_one_idempotent(b);
    if x is Missing || x is List {
        assert(opentide_semantics::number::operand(x) is None);
    } else {
        assert(y is Missing || y is List);
        assert(opentide_semantics::number::operand(y) is None);
    }
}

/// What a call of `add`, `subtract` or `multiply` gives of two values.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_arithmetic_call(e: Env, sign: Sign, a: Value, b: Value)
    requires
        is_plain(sign),
    ensures
        comes_out(e, function_of(sign), seq![a, b], arithmetic(operation_of(sign), one(a), one(b))),
{
    let f = function_of(sign);
    let op = operation_of(sign);
    let (x, y) = (one(a), one(b));
    let given = seq![a, b];
    let args = given.map_values(|v: Value| one(v));
    assert(args =~= seq![x, y]);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, given, false, inner) == Ok::<Value, Stop>(arithmetic(op, x, y)) by {
        reveal(call);
        reveal(function);
        assert(args[0] == x && args[1] == y);
        if x is Missing || y is Missing {
            assert(opentide_semantics::function::some_missing(args));
            lemma_arithmetic_missing(op, a, b);
        } else if x is List || y is List {
            assert(opentide_semantics::function::some_list(args, 0));
            lemma_arithmetic_missing(op, a, b);
        } else {
            assert(!opentide_semantics::function::some_missing(args));
            assert(!opentide_semantics::function::some_list(args, 0));
        }
    }
}

/// Whether the two sides of a sum, a difference or a product are numbers that the
/// query writes, and the result has 32 bits.
pub(super) open spec fn room_spec(left: Val, sign: Sign, right: Val) -> bool {
    match (int_of(left), int_of(right)) {
        (Some(a), Some(b)) => is_plain(sign) && of_32_bits(a) && of_32_bits(b) && of_32_bits(
            match sign {
                Sign::Minus => a - b,
                Sign::Times => a * b,
                _ => a + b,
            },
        ),
        _ => false,
    }
}

/// Whether an expression is a chain of this first operand and these steps.
pub(super) open spec fn chain_of(of: Expr, first: Expr, rest: Seq<(Sign, Expr)>) -> bool {
    match of.says {
        Says::Chain(f, parts) => *f == first && parts@ == rest,
        _ => false,
    }
}

/// The step of a chain that is the part of it at a place.
pub(super) proof fn lemma_chain_step_at(of: Expr, first: Expr, rest: Seq<(Sign, Expr)>, i: int)
    requires
        chain_of(of, first, rest),
        0 <= i < rest.len(),
    ensures
        chain_step(of, i, rest[i].0, rest[i].1),
        chain_first(of, first),
{
}

/// What the term of a sum, a difference or a product is worth of what its two sides
/// are, kept to 32 bits of an `integer` where the numbers do not say that it has them
/// (`room`).
#[verifier::opaque]
pub(super) open spec fn plain_worth(
    left: Val,
    right: Val,
    r: Val,
    operator: Sign,
    room: bool,
) -> bool {
    &&& room ==> room_spec(left, operator, right)
    &&& forall|w: World, at: Scope, a: Value, b: Value|
        #![trigger stays_worth(w, left.term, at, a), stays_worth(w, right.term, at, b)]
        stays_worth(w, left.term, at, a) && stays_worth(w, right.term, at, b) && ((r.ty is Int
            && !room) ==> {
            let v = arithmetic(operation_of(operator), one(a), one(b));
            v is Int || v is Missing
        }) ==> stays_worth(
            w,
            r.term,
            at,
            kept(r.ty is Int && !room, arithmetic(operation_of(operator), one(a), one(b))),
        )
}

/// A value kept to the 32 bits of an `integer` or as it is.
pub(super) open spec fn kept(narrows: bool, v: Value) -> Value {
    if narrows {
        meaning::narrow(Ty::Int, v)
    } else {
        v
    }
}

/// What a chain's step that the lowering writes of its parts says of its types and
/// values, in one question.
pub(super) proof fn lemma_step_facts(
    q: Asked,
    choosing: bool,
    stands: Stands,
    e: Expr,
    m: int,
    sign: Sign,
    next: Expr,
)
    requires
        chain_step(e, m, sign, next),
        covered(q, choosing, e),
        steady(q, stands, e),
    ensures
        typed(q.cols, e),
        covered(q, choosing, next),
        steady(q, stands, next),
        ({
            let ta = meaning::chain_type(q.cols, e, m as nat);
            let tb = meaning::type_of(q.cols, next);
            &&& !uncomputed(ta) && !uncomputed(tb)
            &&& lowered_sum(ta, tb) == meaning::joined_type(ta, tb)
            &&& is_plain(sign) && meaning::joined_type(ta, tb) is Int ==> {
                let raw = arithmetic(
                    operation_of(sign),
                    one(meaning::chain_value(q, e, m as nat)),
                    one(meaning::value(q, next)),
                );
                raw is Int || raw is Missing
            }
            &&& sign is Modulo ==> {
                let raw = meaning::of_row(
                    q,
                    "operator"@,
                    "mod"@,
                    seq![one(meaning::chain_value(q, e, m as nat)), one(meaning::value(q, next))],
                );
                meaning::narrow(meaning::joined_type(ta, tb), raw) == raw
            }
        }),
{
    reveal_with_fuel(everywhere, 2);
    let (first, rest) = match e.says {
        Says::Chain(f, r) => (*f, r@),
        _ => arbitrary(),
    };
    assert(typed(q.cols, e));
    assert(agrees_chain_types(q.cols, e));
    assert(agrees_chain(q, e));
    assert(agrees_range(q, e));
    assert(covered(q, choosing, next));
    assert(steady(q, stands, next));
    let ta = meaning::chain_type(q.cols, e, m as nat);
    let tb = meaning::type_of(q.cols, next);
    let (sign0, next0) = step_at(rest, m);
    assert(sign0 == sign && next0 == next);
    assert(!uncomputed(ta));
    assert(lowered_sum(ta, tb) == meaning::joined_type(ta, tb));
    assert(!uncomputed(tb));
    if is_plain(sign) && meaning::joined_type(ta, tb) is Int {
        let a = meaning::chain_value(q, e, m as nat);
        let b = meaning::value(q, next);
        let name_a = if m == 0 {
            meaning::operand_name(q.cols, first)
        } else {
            "?"@
        };
        let name_b = meaning::operand_name(q.cols, next);
        let raw = unnarrowed(q, sign, a, ta, name_a, b, tb, name_b);
        assert(raw is Int || raw is Missing);
        assert(raw == arithmetic(operation_of(sign), one(a), one(b)));
    }
    if sign is Modulo {
        let a = meaning::chain_value(q, e, m as nat);
        let b = meaning::value(q, next);
        let name_a = if m == 0 {
            meaning::operand_name(q.cols, first)
        } else {
            "?"@
        };
        let name_b = meaning::operand_name(q.cols, next);
        let raw = unnarrowed(q, sign, a, ta, name_a, b, tb, name_b);
        assert(raw == meaning::of_row(q, "operator"@, "mod"@, seq![one(a), one(b)]));
        assert(meaning::narrow(meaning::joined_type(ta, tb), raw) == raw);
    }
}

/// What an operator of the lowering gives for two values is what `meaning` says of a
/// sum, a difference or a product.
pub(super) proof fn lemma_operate_plain(
    q: Asked,
    sign: Sign,
    a: Value,
    ta: Ty,
    name_a: Text,
    b: Value,
    tb: Ty,
    name_b: Text,
)
    requires
        is_plain(sign),
        !(ta is Other),
        !(tb is Other),
    ensures
        meaning::operate(q, sign, a, ta, name_a, b, tb, name_b) == meaning::narrow(
            meaning::joined_type(ta, tb),
            arithmetic(operation_of(sign), one(a), one(b)),
        ),
{
    reveal(meaning::operate);
    let (x, y) = (one(a), one(b));
    if x is Missing || y is Missing || x is List || y is List {
        lemma_arithmetic_missing(operation_of(sign), a, b);
    }
}

/// A sum, a difference or a product of two whole numbers that has 32 bits is that
/// whole number.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_int_arithmetic(sign: Sign, x: int, y: int)
    requires
        is_plain(sign),
        of_32_bits(
            match sign {
                Sign::Minus => x - y,
                Sign::Times => x * y,
                _ => x + y,
            },
        ),
    ensures
        arithmetic(operation_of(sign), Value::Int(x), Value::Int(y)) == Value::Int(
            match sign {
                Sign::Minus => x - y,
                Sign::Times => x * y,
                _ => x + y,
            },
        ),
{
    let n = match sign {
        Sign::Minus => x - y,
        Sign::Times => x * y,
        _ => x + y,
    };
    assert(opentide_semantics::text::fits(n));
    assert(opentide_semantics::number::operand(Value::Int(x)) == Some(Value::Int(x)));
    assert(opentide_semantics::number::operand(Value::Int(y)) == Some(Value::Int(y)));
    let r = arithmetic(operation_of(sign), Value::Int(x), Value::Int(y));
    match sign {
        Sign::Minus => {
            assert(r == opentide_semantics::number::int_value(x + (-1int) * y));
            assert(x + (-1int) * y == x - y);
            assert(r == Value::Int(n));
        },
        Sign::Times => {
            assert(r == opentide_semantics::number::int_value(x * y));
            assert(r == Value::Int(n));
        },
        _ => {
            assert(r == opentide_semantics::number::int_value(x + 1int * y));
            assert(x + 1int * y == x + y);
            assert(r == Value::Int(n));
        },
    }
}

/// A sum, a difference and a product of two values are no list.
pub(super) proof fn lemma_arithmetic_no_list(op: Operation, a: Value, b: Value)
    ensures
        !(arithmetic(op, a, b) is List),
{
}

/// What a call of a function with two terms is worth, of what the terms are worth.
pub(super) proof fn lemma_binary_worth(
    w: World,
    call: Term,
    f: means::Function,
    left: Term,
    right: Term,
    at: Scope,
    a: Value,
    b: Value,
    v: Value,
)
    requires
        made_call(call, f, seq![left, right]),
        stays_worth(w, left, at, a),
        stays_worth(w, right, at, b),
        comes_out(w.env, f, seq![a, b], v),
    ensures
        stays_worth(w, call, at, v),
{
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(w, call, here, v) by {
        assert(worth(w, left, here, a));
        assert(worth(w, right, here, b));
        lemma_call_worth(w, call, f, seq![left, right], here, seq![a, b], v);
    }
}

/// The same of one question.
#[verifier::spinoff_prover]
proof fn lemma_plain_question(
    l: Lower<'_>,
    left: Val,
    rv: Val,
    r: Val,
    e: Expr,
    m: int,
    sign: Sign,
    next: Expr,
    stands: Stands,
    room: bool,
    narrows: bool,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        is_plain(sign),
        chain_step(e, m, sign, next),
        proved(e),
        gives_chain(l, left, e, m, stands),
        gives_expr(l, rv, next, stands),
        r.ty == lowered_sum(left.ty, rv.ty),
        r.one,
        room ==> room_spec(left, sign, rv),
        narrows == (r.ty is Int && !room),
        forall|w: World, at: Scope, a: Value, b: Value|
            #![trigger stays_worth(w, left.term, at, a), stays_worth(w, rv.term, at, b)]
            stays_worth(w, left.term, at, a) && stays_worth(w, rv.term, at, b) && (narrows ==> {
                let v = arithmetic(operation_of(sign), one(a), one(b));
                v is Int || v is Missing
            }) ==> stays_worth(
                w,
                r.term,
                at,
                kept(narrows, arithmetic(operation_of(sign), one(a), one(b))),
            ),
        fits(l, q, w, at),
        covered(q, stands.choosing, e),
        steady(q, stands, e),
    ensures
        stays_worth(w, r.term, at, meaning::chain_value(q, e, (m + 1) as nat)),
        r.one ==> !(meaning::chain_value(q, e, (m + 1) as nat) is List),
{
    hide(covered);
    hide(steady);
    hide(proved);
    lemma_plain_values(l, left, rv, r, e, m, sign, next, stands, q, w, at);
    let a = meaning::chain_value(q, e, m as nat);
    let b = meaning::value(q, next);
    let ta = meaning::chain_type(q.cols, e, m as nat);
    let tb = meaning::type_of(q.cols, next);
    let t = meaning::joined_type(ta, tb);
    let raw = arithmetic(operation_of(sign), one(a), one(b));
    lemma_step_facts(q, stands.choosing, stands, e, m, sign, next);
    lemma_arithmetic_no_list(operation_of(sign), one(a), one(b));
    if narrows {
        assert(t is Int);
        assert(raw is Int || raw is Missing);
    }
    assert(stays_worth(w, r.term, at, kept(narrows, raw)));
    lemma_kept(l, left, rv, r, e, m, sign, next, stands, room, narrows, q, w, at);
}

/// What the two sides of a step are worth, and what the step is.
#[verifier::spinoff_prover]
proof fn lemma_plain_values(
    l: Lower<'_>,
    left: Val,
    rv: Val,
    r: Val,
    e: Expr,
    m: int,
    sign: Sign,
    next: Expr,
    stands: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        is_plain(sign),
        chain_step(e, m, sign, next),
        proved(e),
        gives_chain(l, left, e, m, stands),
        gives_expr(l, rv, next, stands),
        r.ty == lowered_sum(left.ty, rv.ty),
        fits(l, q, w, at),
        covered(q, stands.choosing, e),
        steady(q, stands, e),
    ensures
        r.ty == meaning::joined_type(
            meaning::chain_type(q.cols, e, m as nat),
            meaning::type_of(q.cols, next),
        ),
        stays_worth(w, left.term, at, meaning::chain_value(q, e, m as nat)),
        stays_worth(w, rv.term, at, meaning::value(q, next)),
        meaning::chain_value(q, e, (m + 1) as nat) == meaning::narrow(
            meaning::joined_type(
                meaning::chain_type(q.cols, e, m as nat),
                meaning::type_of(q.cols, next),
            ),
            arithmetic(
                operation_of(sign),
                one(meaning::chain_value(q, e, m as nat)),
                one(meaning::value(q, next)),
            ),
        ),
{
    reveal_with_fuel(everywhere, 2);
    lemma_step_facts(q, stands.choosing, stands, e, m, sign, next);
    let cols = cols_of(l.env);
    let (first, rest) = match e.says {
        Says::Chain(f, rr) => (*f, rr@),
        _ => arbitrary(),
    };
    let a = meaning::chain_value(q, e, m as nat);
    let b = meaning::value(q, next);
    let ta = meaning::chain_type(q.cols, e, m as nat);
    let tb = meaning::type_of(q.cols, next);
    let name_a = if m == 0 {
        meaning::operand_name(q.cols, first)
    } else {
        "?"@
    };
    let name_b = meaning::operand_name(q.cols, next);
    assert(typed(cols, e));
    assert(left.ty == ta);
    assert(rv.ty == tb);
    assert(stays_worth(w, left.term, at, a));
    assert(worth_of(l, rv, next, stands));
    assert(stays_worth(w, rv.term, at, b));
    // Nothing of the chain is an `unsigned_long`.
    assert(!waits(e));
    assert(!meaning::unsigned_after(first, rest, (m + 1) as nat));
    meaning::lemma_chain_step(q, e, first, rest, m as nat);
    lemma_operate_plain(q, sign, a, ta, name_a, b, tb, name_b);
}

/// A sum, a difference or a product that is kept to 32 bits where it need not be,
/// or not where it has them, is the value that `meaning` has.
#[verifier::spinoff_prover]
proof fn lemma_kept(
    l: Lower<'_>,
    left: Val,
    rv: Val,
    r: Val,
    e: Expr,
    m: int,
    sign: Sign,
    next: Expr,
    stands: Stands,
    room: bool,
    narrows: bool,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        is_plain(sign),
        chain_step(e, m, sign, next),
        gives_chain(l, left, e, m, stands),
        gives_expr(l, rv, next, stands),
        r.ty == meaning::joined_type(
            meaning::chain_type(q.cols, e, m as nat),
            meaning::type_of(q.cols, next),
        ),
        room ==> room_spec(left, sign, rv),
        narrows == (r.ty is Int && !room),
        fits(l, q, w, at),
        covered(q, stands.choosing, e),
        steady(q, stands, e),
    ensures
        kept(
            narrows,
            arithmetic(
                operation_of(sign),
                one(meaning::chain_value(q, e, m as nat)),
                one(meaning::value(q, next)),
            ),
        ) == meaning::narrow(
            r.ty,
            arithmetic(
                operation_of(sign),
                one(meaning::chain_value(q, e, m as nat)),
                one(meaning::value(q, next)),
            ),
        ),
{
    reveal_with_fuel(everywhere, 2);
    let cols = cols_of(l.env);
    let (first, rest) = match e.says {
        Says::Chain(f, rr) => (*f, rr@),
        _ => arbitrary(),
    };
    let a = meaning::chain_value(q, e, m as nat);
    let b = meaning::value(q, next);
    let raw = arithmetic(operation_of(sign), one(a), one(b));
    if !narrows && r.ty is Int {
        // The two sides are numbers that the query writes, and the result has 32 bits.
        assert(room_spec(left, sign, rv));
        let (x, y) = (int_of(left)->0, int_of(rv)->0);
        assert(typed(cols, e));
        assert(m == 0);
        assert(shaped(cols, left, first));
        assert(typed(cols, next));
        assert(!written_only(next));
        assert(shaped(cols, rv, next));
        lemma_whole_value(q, first, x);
        lemma_whole_value(q, next, y);
        assert(meaning::chain_value(q, e, 0) == meaning::value(q, first));
        assert(a == Value::Int(x) && b == Value::Int(y));
        assert(one(a) == a && one(b) == b);
        lemma_int_arithmetic(sign, x, y);
        assert(of_32_bits(
            match sign {
                Sign::Minus => x - y,
                Sign::Times => x * y,
                _ => x + y,
            },
        ));
    }
}

/// A step of a chain that is a sum, a difference or a product: the term of it is
/// worth what the chain has after the step.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_plain_chain(
    l: Lower<'_>,
    left: Val,
    rv: Val,
    r: Val,
    e: Expr,
    m: int,
    sign: Sign,
    next: Expr,
    stands: Stands,
    room: bool,
    narrows: bool,
)
    requires
        is_plain(sign),
        chain_step(e, m, sign, next),
        proved(e),
        gives_chain(l, left, e, m, stands),
        gives_expr(l, rv, next, stands),
        r.ty == lowered_sum(left.ty, rv.ty),
        r.one,
        bare_term(r.term),
        room ==> room_spec(left, sign, rv),
        narrows == (r.ty is Int && !room),
        forall|w: World, at: Scope, a: Value, b: Value|
            #![trigger stays_worth(w, left.term, at, a), stays_worth(w, rv.term, at, b)]
            stays_worth(w, left.term, at, a) && stays_worth(w, rv.term, at, b) && (narrows ==> {
                let v = arithmetic(operation_of(sign), one(a), one(b));
                v is Int || v is Missing
            }) ==> stays_worth(
                w,
                r.term,
                at,
                kept(narrows, arithmetic(operation_of(sign), one(a), one(b))),
            ),
    ensures
        gives_chain(l, r, e, m + 1, stands),
{
    let cols = cols_of(l.env);
    let (first, rest) = match e.says {
        Says::Chain(f, rr) => (*f, rr@),
        _ => arbitrary(),
    };
    if l.aggs is None && typed(cols, e) {
        reveal_with_fuel(everywhere, 2);
        assert(agrees_chain_types(cols, e));
        assert(typed(cols, next));
        assert(agrees_read(e));
        assert(!written_only(next));
        assert(shaped(cols, rv, next));
        assert(left.ty == meaning::chain_type(cols, e, m as nat));
        let (sign0, next0) = step_at(rest, m);
        assert(sign0 == sign && next0 == next);
        assert(meaning::chain_type(cols, e, (m + 1) as nat) == meaning::joined_type(
            meaning::chain_type(cols, e, m as nat),
            meaning::type_of(cols, next),
        ));
        assert(r.ty == lowered_sum(left.ty, rv.ty));
    }
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_worth(w, r.term, at, meaning::chain_value(q, e, (m + 1) as nat))]
        fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) implies {
        &&& stays_worth(w, r.term, at, meaning::chain_value(q, e, (m + 1) as nat))
        &&& r.one ==> !(meaning::chain_value(q, e, (m + 1) as nat) is List)
    } by {
        lemma_plain_question(l, left, rv, r, e, m, sign, next, stands, room, narrows, q, w, at);
    }
}

/// A chain that has no step reads as nothing.
pub(super) proof fn lemma_chain_unread(cols: meaning::Columns, of: Expr)
    requires
        of.says matches Says::Chain(_, rest) && rest@.len() == 0,
    ensures
        !typed(cols, of),
{
    hide(agrees_chain_types);
    if typed(cols, of) {
        assert(agrees_read(of));
    }
}

/// What a chain has after one step more, and what that step is.
pub(super) proof fn lemma_chain_next_proved(
    l: Lower<'_>,
    before: Lower<'_>,
    so_far: Val,
    r: Val,
    of: Expr,
    n: int,
    operator: Sign,
    right: Expr,
    first: Expr,
    stands: Stands,
)
    requires
        keeps(l, before),
        chain_so_far(l, so_far, of, n, stands),
        chain_step(of, n, operator, right),
        chain_first(of, first),
        proved(of),
        steps(before, so_far, first, operator, right, r, stands),
    ensures
        chain_so_far(l, r, of, n + 1, stands),
        bare_term(r.term),
{
    reveal(chain_so_far);
    lemma_same_chain(before, l, so_far, of, n, stands);
    assert(gives_chain(before, so_far, of, n, stands));
    assert(gives_chain(before, r, of, n + 1, stands) && bare_term(r.term));
    lemma_same_chain(l, before, r, of, n + 1, stands);
}

/// A step that the engine is asked of, where the type is not computed here, is
/// no step that a typed chain has.
pub(super) proof fn lemma_calendar_steps(
    l: Lower<'_>,
    left: Val,
    r: Val,
    first: Expr,
    operator: Sign,
    right: Expr,
    stands: Stands,
    months: bool,
    length: Option<Length>,
)
    requires
        bare_term(r.term),
        spans(right, length),
        months == (length matches Some(Length::Months(_))),
        months || uncomputed(left.ty),
    ensures
        steps(l, left, first, operator, right, r, stands),
{
    assert forall|e: Expr, m: int| #[trigger]
        chain_step(e, m, operator, right) && chain_first(e, first) && proved(e) && gives_chain(
            l,
            left,
            e,
            m,
            stands,
        ) implies gives_chain(l, r, e, m + 1, stands) && bare_term(r.term) by {
        reveal_with_fuel(everywhere, 2);
        let cols = cols_of(l.env);
        let rest = match e.says {
            Says::Chain(_, rr) => rr@,
            _ => arbitrary(),
        };
        if typed(cols, e) {
            assert(agrees_chain_types(cols, e));
            assert(typed(cols, right));
            let (sign0, next0) = step_at(rest, m);
            assert(next0 == right);
            if months {
                assert(calendar(meaning::span_of(right)));
            } else {
                assert(left.ty == meaning::chain_type(cols, e, m as nat) || l.aggs is Some);
            }
            if l.aggs is None {
                assert(false);
            }
        }
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::chain_value(q, e, (m + 1) as nat))]
            fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) implies {
            &&& stays_worth(w, r.term, at, meaning::chain_value(q, e, (m + 1) as nat))
            &&& r.one ==> !(meaning::chain_value(q, e, (m + 1) as nat) is List)
        } by {
            assert(typed(q.cols, e));
            assert(typed(cols, e));
            assert(l.aggs is None);
            assert(false);
        }
    }
}

/// A difference of an `unsigned_long` is no step of a chain that is proved.
pub(super) proof fn lemma_no_unsigned(
    l: Lower<'_>,
    left: Val,
    r: Val,
    first: Expr,
    operator: Sign,
    right: Expr,
    stands: Stands,
)
    requires
        operator is Minus && (lowered_unsigned(first) || lowered_unsigned(right)),
    ensures
        steps(l, left, first, operator, right, r, stands),
{
    assert forall|e: Expr, m: int| #[trigger]
        chain_step(e, m, operator, right) && chain_first(e, first) && proved(e) && gives_chain(
            l,
            left,
            e,
            m,
            stands,
        ) implies gives_chain(l, r, e, m + 1, stands) && bare_term(r.term) by {
        reveal_with_fuel(everywhere, 1);
        assert(!waits(e));
        assert(false);
    }
}

/// A sum, a difference or a product that the lowering writes is a step of a chain.
pub(super) proof fn lemma_plain_steps(
    l: Lower<'_>,
    left: Val,
    rv: Val,
    r: Val,
    first: Expr,
    operator: Sign,
    right: Expr,
    stands: Stands,
)
    requires
        is_plain(operator),
        proved(right) ==> gives_expr(l, rv, right, stands),
        r.ty == lowered_sum(left.ty, rv.ty),
        r.one,
        bare_term(r.term),
        exists|room: bool| #[trigger] plain_worth(left, rv, r, operator, room),
    ensures
        steps(l, left, first, operator, right, r, stands),
{
    let room = choose|room: bool| plain_worth(left, rv, r, operator, room);
    reveal(plain_worth);
    assert forall|e: Expr, m: int| #[trigger]
        chain_step(e, m, operator, right) && chain_first(e, first) && proved(e) && gives_chain(
            l,
            left,
            e,
            m,
            stands,
        ) implies gives_chain(l, r, e, m + 1, stands) && bare_term(r.term) by {
        reveal_with_fuel(everywhere, 2);
        assert(proved(right));
        lemma_plain_chain(
            l,
            left,
            rv,
            r,
            e,
            m,
            operator,
            right,
            stands,
            room,
            r.ty is Int && !room,
        );
    }
}

/// What a box that the lowering writes says of itself.
pub(super) proof fn lemma_boxed_bare(b: Boxed, r: Term)
    requires
        r.formal() == formal::Json::Object(b.says()),
        plainly(r.formal()),
    ensures
        bare_term(r),
{
    reveal_strlit("const");
    reveal_strlit("field");
    reveal_strlit("bool");
    let says = b.says();
    assert forall|k: int| 0 <= k < says.len() implies (#[trigger] says[k]).0 != "const"@
        && says[k].0 != "field"@ && says[k].0 != "bool"@ by {
        reveal_strlit("box");
        reveal_strlit("args");
        reveal_strlit("why");
        reveal_strlit("reads");
        reveal_strlit("same_answer");
        reveal_strlit("on_failure");
    }
    lemma_under(says, "const"@, -1);
    lemma_under(says, "field"@, -1);
    lemma_under(says, "bool"@, -1);
}

/// A call without options says nothing of its own but its function and arguments.
pub(super) proof fn lemma_call_bare(r: Term, name: Text, args: Seq<Term>)
    requires
        r.formal() == call_json(name, each(args)),
        plainly(r.formal()),
    ensures
        bare_term(r),
{
    reveal_strlit("const");
    reveal_strlit("field");
    reveal_strlit("bool");
    reveal_strlit("call");
    reveal_strlit("args");
    lemma_calls(name, each(args));
}

/// A call of `multiply` is one.
pub(super) proof fn lemma_multiply_call(r: Term, args: Seq<Term>)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(args),
                xs,
            ) && says_function(call_json("multiply"@, each(args)), f)),
    ensures
        made_call(r, means::Function::Multiply, args),
{
    function_names!();
    reveal_strlit("multiply");
    reveal_strlit("call");
    reveal_strlit("args");
    lemma_calls("multiply"@, each(args));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == means::Function::Multiply && terms_say(
        each(args),
        xs,
    )) by {
        reveal(says_function);
        reveal(opentide_semantics::form::function_form);
    }
}

/// The call of a sum, a difference or a product is one of its function.
pub(super) proof fn lemma_plain_call(call: Term, given: Seq<Term>, operator: Sign)
    requires
        is_plain(operator),
        call.formal() == call_json(
            match operator {
                Sign::Minus => "subtract"@,
                Sign::Times => "multiply"@,
                _ => "add"@,
            },
            each(given),
        ),
        plainly(call.formal()),
        forall|x: means::Term| #[trigger]
            says_term(call.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(given),
                xs,
            ) && says_function(
                call_json(
                    match operator {
                        Sign::Minus => "subtract"@,
                        Sign::Times => "multiply"@,
                        _ => "add"@,
                    },
                    each(given),
                ),
                f,
            )),
    ensures
        made_call(call, function_of(operator), given),
        bare_term(call),
{
    match operator {
        Sign::Minus => {
            lemma_subtract_call(call, given);
            lemma_call_bare(call, "subtract"@, given);
        },
        Sign::Times => {
            lemma_multiply_call(call, given);
            lemma_call_bare(call, "multiply"@, given);
        },
        _ => {
            lemma_add_call(call, given);
            lemma_call_bare(call, "add"@, given);
        },
    }
}

/// What the term of a step is worth, kept to 32 bits or not.
pub(super) proof fn lemma_plain_term(
    call: Term,
    term: Term,
    lt: Term,
    rt: Term,
    operator: Sign,
    narrows: bool,
)
    requires
        is_plain(operator),
        made_call(call, function_of(operator), seq![lt, rt]),
        bare_term(call),
        narrows ==> narrowed(term, call),
        !narrows ==> term == call,
    ensures
        bare_term(term),
        forall|w: World, at: Scope, a: Value, b: Value|
            #![trigger stays_worth(w, lt, at, a), stays_worth(w, rt, at, b)]
            stays_worth(w, lt, at, a) && stays_worth(w, rt, at, b) && (narrows ==> {
                let v = arithmetic(operation_of(operator), one(a), one(b));
                v is Int || v is Missing
            }) ==> stays_worth(
                w,
                term,
                at,
                kept(narrows, arithmetic(operation_of(operator), one(a), one(b))),
            ),
{
    if narrows {
        assert(bare_term(term));
    }
    assert forall|w: World, at: Scope, a: Value, b: Value|
        stays_worth(w, lt, at, a) && stays_worth(w, rt, at, b) && (narrows ==> {
            let v = arithmetic(operation_of(operator), one(a), one(b));
            v is Int || v is Missing
        }) implies #[trigger] stays_worth(
        w,
        term,
        at,
        kept(narrows, arithmetic(operation_of(operator), one(a), one(b))),
    ) by {
        let v = arithmetic(operation_of(operator), one(a), one(b));
        lemma_arithmetic_call(w.env, operator, a, b);
        lemma_binary_worth(w, call, function_of(operator), lt, rt, at, a, b, v);
    }
}

/// A rest of two values, which the profile's row of `%` gives, is a step of a chain.
pub(super) proof fn lemma_modulo_steps(
    l: Lower<'_>,
    after: Lower<'_>,
    left: Val,
    rv: Val,
    r: Val,
    first: Expr,
    operator: Sign,
    right: Expr,
    stands: Stands,
    given: Seq<Val>,
)
    requires
        keeps(l, after),
        operator is Modulo,
        proved(right) ==> gives_expr(l, rv, right, stands),
        given =~= seq![left, rv],
        filled_row(after, r, "operator"@, "mod"@, given),
        bare_term(r.term),
        r.ty == lowered_sum(left.ty, rv.ty),
        r.one,
    ensures
        steps(l, left, first, operator, right, r, stands),
{
    assert forall|e: Expr, m: int| #[trigger]
        chain_step(e, m, operator, right) && chain_first(e, first) && proved(e) && gives_chain(
            l,
            left,
            e,
            m,
            stands,
        ) implies gives_chain(l, r, e, m + 1, stands) && bare_term(r.term) by {
        reveal_with_fuel(everywhere, 2);
        assert(proved(right));
        lemma_modulo_chain(l, after, left, rv, r, e, m, operator, right, stands, given);
    }
}

/// The same of one step of a chain.
#[verifier::spinoff_prover]
proof fn lemma_modulo_chain(
    l: Lower<'_>,
    after: Lower<'_>,
    left: Val,
    rv: Val,
    r: Val,
    e: Expr,
    m: int,
    sign: Sign,
    next: Expr,
    stands: Stands,
    given: Seq<Val>,
)
    requires
        keeps(l, after),
        sign is Modulo,
        chain_step(e, m, sign, next),
        proved(e),
        gives_chain(l, left, e, m, stands),
        gives_expr(l, rv, next, stands),
        given =~= seq![left, rv],
        filled_row(after, r, "operator"@, "mod"@, given),
        bare_term(r.term),
        r.ty == lowered_sum(left.ty, rv.ty),
        r.one,
    ensures
        gives_chain(l, r, e, m + 1, stands),
{
    let cols = cols_of(l.env);
    let (first, rest) = match e.says {
        Says::Chain(f, rr) => (*f, rr@),
        _ => arbitrary(),
    };
    if l.aggs is None && typed(cols, e) {
        reveal_with_fuel(everywhere, 2);
        assert(agrees_chain_types(cols, e));
        assert(typed(cols, next));
        assert(agrees_read(e));
        assert(!written_only(next));
        assert(shaped(cols, rv, next));
        let (sign0, next0) = step_at(rest, m);
        assert(sign0 == sign && next0 == next);
        assert(left.ty == meaning::chain_type(cols, e, m as nat));
        assert(meaning::chain_type(cols, e, (m + 1) as nat) == meaning::joined_type(
            meaning::chain_type(cols, e, m as nat),
            meaning::type_of(cols, next),
        ));
    }
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_worth(w, r.term, at, meaning::chain_value(q, e, (m + 1) as nat))]
        fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) implies {
        &&& stays_worth(w, r.term, at, meaning::chain_value(q, e, (m + 1) as nat))
        &&& r.one ==> !(meaning::chain_value(q, e, (m + 1) as nat) is List)
    } by {
        lemma_modulo_question(l, after, left, rv, r, e, m, sign, next, stands, given, q, w, at);
    }
}

/// The same of one question.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn lemma_modulo_question(
    l: Lower<'_>,
    after: Lower<'_>,
    left: Val,
    rv: Val,
    r: Val,
    e: Expr,
    m: int,
    sign: Sign,
    next: Expr,
    stands: Stands,
    given: Seq<Val>,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        keeps(l, after),
        sign is Modulo,
        chain_step(e, m, sign, next),
        proved(e),
        gives_chain(l, left, e, m, stands),
        gives_expr(l, rv, next, stands),
        given =~= seq![left, rv],
        filled_row(after, r, "operator"@, "mod"@, given),
        r.one,
        fits(l, q, w, at),
        covered(q, stands.choosing, e),
        steady(q, stands, e),
    ensures
        stays_worth(w, r.term, at, meaning::chain_value(q, e, (m + 1) as nat)),
        r.one ==> !(meaning::chain_value(q, e, (m + 1) as nat) is List),
{
    hide(covered);
    hide(steady);
    hide(proved);
    hide(filled_row);
    hide(rest_row);
    hide(holds_values);
    lemma_modulo_values(l, left, rv, e, m, sign, next, stands, q, w, at);
    let a = meaning::chain_value(q, e, m as nat);
    let b = meaning::value(q, next);
    let ta = meaning::chain_type(q.cols, e, m as nat);
    let tb = meaning::type_of(q.cols, next);
    let name_a = if m == 0 {
        meaning::operand_name(q.cols, step_first(e))
    } else {
        "?"@
    };
    let name_b = meaning::operand_name(q.cols, next);
    lemma_modulo_row(l, q, w, at, a, ta, name_a, b, tb, name_b);
    lemma_side_facts(l, left, e, m, stands, q, w, at);
    lemma_next_facts(l, rv, e, m, sign, next, stands, q, w, at);
    lemma_two_held(w, at, left, rv, a, b);
    lemma_modulo_filled(l, after, r, given, q, w, at, a, b);
    lemma_row_not_list(l, q, w, at, a, b);
}

/// The row of `%` filled with two terms is worth what it gives of their values.
#[verifier::spinoff_prover]
proof fn lemma_modulo_filled(
    l: Lower<'_>,
    after: Lower<'_>,
    r: Val,
    given: Seq<Val>,
    q: Asked,
    w: World,
    at: Scope,
    a: Value,
    b: Value,
)
    requires
        keeps(l, after),
        fits(l, q, w, at),
        filled_row(after, r, "operator"@, "mod"@, given),
        holds_values(w, at, given, seq![a, b]),
    ensures
        stays_worth(w, r.term, at, rest_row(q.env, q.own, q.now, a, b)),
{
    assert(fits(after, q, w, at));
    let row = rest_row(q.env, q.own, q.now, a, b);
    assert(meaning::of_row(q, "operator"@, "mod"@, seq![a, b]) == row);
    assert(stays_worth(w, r.term, at, meaning::of_row(q, "operator"@, "mod"@, seq![a, b])));
}

/// The first operand of a chain.
pub(super) open spec fn step_first(of: Expr) -> Expr {
    match of.says {
        Says::Chain(f, _) => *f,
        _ => of,
    }
}

/// The rows of `%` give no list.
#[verifier::spinoff_prover]
proof fn lemma_row_not_list(l: Lower<'_>, q: Asked, w: World, at: Scope, a: Value, b: Value)
    requires
        fits(l, q, w, at),
    ensures
        !(rest_row(q.env, q.own, q.now, a, b) is List),
{
    assert(rows_hold());
}

/// What `meaning` says of a rest is what the row gives.
#[verifier::spinoff_prover]
proof fn lemma_modulo_row(
    l: Lower<'_>,
    q: Asked,
    w: World,
    at: Scope,
    a: Value,
    ta: Ty,
    name_a: Text,
    b: Value,
    tb: Ty,
    name_b: Text,
)
    requires
        fits(l, q, w, at),
        !(ta is Other),
        !(tb is Other),
        ({
            let raw = meaning::of_row(q, "operator"@, "mod"@, seq![one(a), one(b)]);
            meaning::narrow(meaning::joined_type(ta, tb), raw) == raw
        }),
    ensures
        meaning::operate(q, Sign::Modulo, a, ta, name_a, b, tb, name_b) == rest_row(
            q.env,
            q.own,
            q.now,
            a,
            b,
        ),
{
    assert(rows_hold());
    lemma_operate_rest(q, a, ta, name_a, b, tb, name_b);
}

/// Two terms with the values they are worth are the arguments of a row.
proof fn lemma_two_held(w: World, at: Scope, left: Val, rv: Val, a: Value, b: Value)
    requires
        plainly(left.term.formal()),
        plainly(rv.term.formal()),
        stays_worth(w, left.term, at, a),
        stays_worth(w, rv.term, at, b),
        left.one ==> !(a is List),
        rv.one ==> !(b is List),
    ensures
        holds_values(w, at, seq![left, rv], seq![a, b]),
{
    let args = seq![left, rv];
    let values = seq![a, b];
    assert forall|i: int| 0 <= i < args.len() implies {
        &&& plainly((#[trigger] args[i]).term.formal())
        &&& stays_worth(w, args[i].term, at, values[i])
        &&& args[i].one ==> !(values[i] is List)
    } by {
        if i == 0 {
            assert(args[0] == left && values[0] == a);
        } else {
            assert(args[1] == rv && values[1] == b);
        }
    }
}

/// What the step of a rest is, in the words of `meaning`.
#[verifier::spinoff_prover]
proof fn lemma_modulo_values(
    l: Lower<'_>,
    left: Val,
    rv: Val,
    e: Expr,
    m: int,
    sign: Sign,
    next: Expr,
    stands: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        sign is Modulo,
        chain_step(e, m, sign, next),
        proved(e),
        gives_chain(l, left, e, m, stands),
        gives_expr(l, rv, next, stands),
        fits(l, q, w, at),
        covered(q, stands.choosing, e),
        steady(q, stands, e),
    ensures
        stays_worth(w, left.term, at, meaning::chain_value(q, e, m as nat)),
        stays_worth(w, rv.term, at, meaning::value(q, next)),
        meaning::chain_value(q, e, (m + 1) as nat) == meaning::operate(
            q,
            Sign::Modulo,
            meaning::chain_value(q, e, m as nat),
            meaning::chain_type(q.cols, e, m as nat),
            if m == 0 {
                meaning::operand_name(q.cols, step_first(e))
            } else {
                "?"@
            },
            meaning::value(q, next),
            meaning::type_of(q.cols, next),
            meaning::operand_name(q.cols, next),
        ),
        !(meaning::chain_type(q.cols, e, m as nat) is Other),
        !(meaning::type_of(q.cols, next) is Other),
        ({
            let raw = meaning::of_row(
                q,
                "operator"@,
                "mod"@,
                seq![one(meaning::chain_value(q, e, m as nat)), one(meaning::value(q, next))],
            );
            meaning::narrow(
                meaning::joined_type(
                    meaning::chain_type(q.cols, e, m as nat),
                    meaning::type_of(q.cols, next),
                ),
                raw,
            ) == raw
        }),
{
    reveal_with_fuel(everywhere, 2);
    lemma_step_facts(q, stands.choosing, stands, e, m, sign, next);
    let cols = cols_of(l.env);
    let (first, rest) = match e.says {
        Says::Chain(f, rr) => (*f, rr@),
        _ => arbitrary(),
    };
    let a = meaning::chain_value(q, e, m as nat);
    let b = meaning::value(q, next);
    let ta = meaning::chain_type(q.cols, e, m as nat);
    let tb = meaning::type_of(q.cols, next);
    assert(typed(cols, e));
    assert(left.ty == ta);
    assert(rv.ty == tb);
    assert(stays_worth(w, left.term, at, a));
    assert(worth_of(l, rv, next, stands));
    assert(stays_worth(w, rv.term, at, b));
    // Nothing of the chain is an `unsigned_long`.
    assert(!waits(e));
    assert(!meaning::unsigned_after(first, rest, (m + 1) as nat));
    meaning::lemma_chain_step(q, e, first, rest, m as nat);
}

/// What the step of a quotient is, in the words of `meaning`.
#[verifier::spinoff_prover]
proof fn lemma_over_values(
    l: Lower<'_>,
    left: Val,
    rv: Val,
    e: Expr,
    m: int,
    sign: Sign,
    next: Expr,
    stands: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        sign is Over,
        chain_step(e, m, sign, next),
        proved(e),
        gives_chain(l, left, e, m, stands),
        gives_expr(l, rv, next, stands),
        fits(l, q, w, at),
        covered(q, stands.choosing, e),
        steady(q, stands, e),
    ensures
        stays_worth(w, left.term, at, meaning::chain_value(q, e, m as nat)),
        stays_worth(w, rv.term, at, meaning::value(q, next)),
        meaning::chain_value(q, e, (m + 1) as nat) == meaning::operate(
            q,
            Sign::Over,
            meaning::chain_value(q, e, m as nat),
            meaning::chain_type(q.cols, e, m as nat),
            if m == 0 {
                meaning::operand_name(q.cols, step_first(e))
            } else {
                "?"@
            },
            meaning::value(q, next),
            meaning::type_of(q.cols, next),
            meaning::operand_name(q.cols, next),
        ),
        !(meaning::chain_type(q.cols, e, m as nat) is Other),
        !(meaning::type_of(q.cols, next) is Other),
{
    reveal_with_fuel(everywhere, 2);
    lemma_step_facts(q, stands.choosing, stands, e, m, sign, next);
    let cols = cols_of(l.env);
    let (first, rest) = match e.says {
        Says::Chain(f, rr) => (*f, rr@),
        _ => arbitrary(),
    };
    let a = meaning::chain_value(q, e, m as nat);
    let b = meaning::value(q, next);
    let ta = meaning::chain_type(q.cols, e, m as nat);
    let tb = meaning::type_of(q.cols, next);
    assert(typed(cols, e));
    assert(left.ty == ta);
    assert(rv.ty == tb);
    assert(stays_worth(w, left.term, at, a));
    assert(worth_of(l, rv, next, stands));
    assert(stays_worth(w, rv.term, at, b));
    // Nothing of the chain is an `unsigned_long`.
    assert(!waits(e));
    assert(!meaning::unsigned_after(first, rest, (m + 1) as nat));
    meaning::lemma_chain_step(q, e, first, rest, m as nat);
}

/// What the left side of a step is, of a question.
#[verifier::spinoff_prover]
proof fn lemma_side_facts(
    l: Lower<'_>,
    left: Val,
    e: Expr,
    m: int,
    stands: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        gives_chain(l, left, e, m, stands),
        fits(l, q, w, at),
        covered(q, stands.choosing, e),
        steady(q, stands, e),
    ensures
        plainly(left.term.formal()),
        left.one ==> !(meaning::chain_value(q, e, m as nat) is List),
{
    assert(stays_worth(w, left.term, at, meaning::chain_value(q, e, m as nat)));
}

/// What the right side of a step is, of a question.
#[verifier::spinoff_prover]
proof fn lemma_next_facts(
    l: Lower<'_>,
    rv: Val,
    e: Expr,
    m: int,
    sign: Sign,
    next: Expr,
    stands: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        chain_step(e, m, sign, next),
        gives_expr(l, rv, next, stands),
        fits(l, q, w, at),
        covered(q, stands.choosing, e),
        steady(q, stands, e),
    ensures
        plainly(rv.term.formal()),
        rv.one ==> !(meaning::value(q, next) is List),
{
    hide(covered);
    hide(steady);
    lemma_step_facts(q, stands.choosing, stands, e, m, sign, next);
    assert(covered(q, stands.choosing, next));
    assert(steady(q, stands, next));
    assert(worth_of(l, rv, next, stands));
    assert(stays_worth(w, rv.term, at, meaning::value(q, next)));
}

/// What `meaning` says of a rest of two values is what the row of `%` gives.
#[verifier::spinoff_prover]
proof fn lemma_operate_rest(
    q: Asked,
    a: Value,
    ta: Ty,
    name_a: Text,
    b: Value,
    tb: Ty,
    name_b: Text,
)
    requires
        rows_hold(),
        !(ta is Other),
        !(tb is Other),
        ({
            let raw = meaning::of_row(q, "operator"@, "mod"@, seq![one(a), one(b)]);
            meaning::narrow(meaning::joined_type(ta, tb), raw) == raw
        }),
    ensures
        meaning::operate(q, Sign::Modulo, a, ta, name_a, b, tb, name_b) == rest_row(
            q.env,
            q.own,
            q.now,
            a,
            b,
        ),
{
    reveal(meaning::operate);
    let (x, y) = (one(a), one(b));
    let row = rest_row(q.env, q.own, q.now, a, b);
    let row_one = rest_row(q.env, q.own, q.now, x, y);
    assert(row == row_one);
    assert(one(a) is Missing || one(a) is List || one(b) is Missing || one(b) is List
        ==> row is Missing);
    assert(meaning::of_row(q, "operator"@, "mod"@, seq![x, y]) == row_one);
}

// `LOG` -------------------------------------------------------------------------------
/// What a `LOG` gives of a value, by its base: e where there is none.
pub(super) open spec fn logged(base: Option<Value>, x: Value) -> Value {
    match base {
        None => real_call(RealFunction::Ln, one(x), one(x)),
        Some(b) => real_call(RealFunction::Log, one(x), b),
    }
}

/// What a call of `log` gives of a value.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_logged_call(e: Env, base: Option<Value>, x: Value)
    ensures
        comes_out(e, means::Function::Log { base }, seq![x], logged(base, x)),
{
    let f = means::Function::Log { base };
    let given = seq![x];
    let args = given.map_values(|v: Value| one(v));
    assert(args =~= seq![one(x)]);
    lemma_one_idempotent(x);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, given, false, inner) == Ok::<Value, Stop>(logged(base, x)) by {
        reveal(call);
        reveal(function);
        let y = one(x);
        assert(args[0] == y);
        if y is Missing {
            assert(opentide_semantics::function::some_missing(args));
        } else if y is List {
            assert(opentide_semantics::function::some_list(args, 0));
        } else {
            assert(!opentide_semantics::function::some_missing(args));
            assert(!opentide_semantics::function::some_list(args, 0));
        }
    }
}

/// A call of `log` without options is `log` of e.
pub(super) proof fn lemma_log_call(r: Term, args: Seq<Term>)
    requires
        plainly(r.formal()),
        r.formal() == call_json("log"@, each(args)),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(args),
                xs,
            ) && says_function(call_json("log"@, each(args)), f)),
    ensures
        made_call(r, means::Function::Log { base: None }, args),
        bare_term(r),
{
    function_names!();
    reveal_strlit("log");
    reveal_strlit("call");
    reveal_strlit("args");
    reveal_strlit("base");
    lemma_call_bare(r, "log"@, args);
    lemma_calls("log"@, each(args));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == means::Function::Log { base: None }
        && terms_say(each(args), xs)) by {
        reveal(says_function);
        reveal(opentide_semantics::form::function_form);
        reveal(opentide_semantics::form::log_form);
    }
}

/// A call of `log` with a base is read as such.
pub(super) proof fn lemma_log_base_made(
    first: Term,
    r: Term,
    args: Seq<Term>,
    j: formal::Json,
    b: Value,
)
    requires
        first.formal() == call_json("log"@, each(args)),
        plainly(first.formal()),
        put_in(first.formal(), "base"@, j, r.formal()),
        opentide_semantics::form::a_number(j) == Some(b),
    ensures
        plainly(r.formal()),
        get(r.formal(), "const"@) is None,
        get(r.formal(), "field"@) is None,
        made_call(r, means::Function::Log { base: Some(b) }, args),
{
    function_names!();
    reveal_strlit("base");
    reveal_strlit("call");
    reveal_strlit("args");
    reveal_strlit("lists");
    reveal_strlit("field");
    reveal_strlit("const");
    reveal_strlit("row");
    lemma_one_option(first.formal(), "log"@, each(args), "base"@, j, r.formal());
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::Log { base: Some(b) })
        && terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "log"@, each(args), x);
        reveal(opentide_semantics::form::function_form);
        reveal(opentide_semantics::form::log_form);
    }
}

/// The call of `log` with the base of a constant is `log` to the value of that constant.
pub(super) proof fn lemma_log_base_made_of(
    first: Term,
    r: Term,
    args: Seq<Term>,
    j: formal::Json,
    of: Constant,
)
    requires
        first.formal() == call_json("log"@, each(args)),
        plainly(first.formal()),
        j == of.says().0,
        value_in(of) is Some,
        value_in(of)->0 is Int || value_in(of)->0 is Real,
        put_in(first.formal(), "base"@, j, r.formal()),
    ensures
        plainly(r.formal()),
        get(r.formal(), "const"@) is None,
        get(r.formal(), "field"@) is None,
        made_call(r, means::Function::Log { base: value_in(of) }, args),
        bare_term(r),
{
    reveal_strlit("bool");
    match of {
        Constant::Int(n) => {
            assert(opentide_semantics::form::a_number(j) == Some(value_in(of)->0));
        },
        Constant::Real(x) => {
            assert(opentide_semantics::form::a_number(j) == Some(value_in(of)->0));
        },
        _ => {},
    }
    lemma_log_base_made(first, r, args, j, value_in(of)->0);
    lemma_calls("log"@, each(args));
}

/// The type of a `LOG`.
pub(super) proof fn lemma_log_typed(cols: meaning::Columns, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ == "log"@,
    ensures
        meaning::type_of(cols, of) == Ty::Double,
        meaning::single(cols, of),
{
    function_names!();
}

/// What `meaning` says of a `LOG`.
pub(super) proof fn lemma_log_value(q: Asked, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ == "log"@,
        !(c.kind is Aggregate),
    ensures
        meaning::value(q, of) == meaning::log(q, c, meaning::values_to(q, of, c.args@.len())),
{
    function_names!();
    lemma_call_value(q, of, c);
    reveal(meaning::called);
}

/// A number the query writes is the number that is read of it.
pub(super) proof fn lemma_number_value(q: Asked, of: Expr, written: Text)
    requires
        of.says matches Says::Number(s) && s@ == written,
    ensures
        meaning::value(q, of) == meaning::written_number(written, false),
{
    reveal_with_fuel(meaning::value, 2);
}

/// `LOG` of one argument, e being the base, gives the logarithm of what it is given.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_log_one(
    l: Lower<'_>,
    args: Seq<Expr>,
    of: Val,
    made: Term,
    r: Val,
    stands: Stands,
)
    requires
        args.len() == 1,
        gives_expr(l, of, args[0], stands),
        made_call(made, means::Function::Log { base: None }, seq![of.term]),
        bare_term(made),
        r.term == made,
        r.ty == Ty::Double,
        r.one,
    ensures
        forall|e: Expr| #[trigger] calls(e, "log"@, args) ==> gives_expr(l, r, e, stands),
{
    let cols = cols_of(l.env);
    assert forall|e: Expr| #[trigger] calls(e, "log"@, args) implies gives_expr(
        l,
        r,
        e,
        stands,
    ) by {
        let c = match e.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        if typed(cols, e) {
            lemma_log_typed(cols, e, c);
            lemma_shaped_call(cols, r, e, c);
        }
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, e))]
            fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) ==> {
                &&& stays_worth(w, r.term, at, meaning::value(q, e))
                &&& r.one ==> !(meaning::value(q, e) is List)
            } by {
            if fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) {
                lemma_log_one_at(l, args, of, made, stands, e, c, q, w, at);
            }
        }
    }
}

/// [`lemma_log_one`] where the call is asked.
#[verifier::spinoff_prover]
proof fn lemma_log_one_at(
    l: Lower<'_>,
    args: Seq<Expr>,
    of: Val,
    made: Term,
    stands: Stands,
    e: Expr,
    c: Call,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        args.len() == 1,
        gives_expr(l, of, args[0], stands),
        made_call(made, means::Function::Log { base: None }, seq![of.term]),
        e.says == Says::Call(c),
        calls(e, "log"@, args),
        fits(l, q, w, at),
        covered(q, stands.choosing, e),
        steady(q, stands, e),
    ensures
        stays_worth(w, made, at, meaning::value(q, e)),
        !(meaning::value(q, e) is List),
{
    hide(covered);
    hide(steady);
    hide(typed);
    hide(shaped);
    hide(meaning::value);
    lemma_argument(l, l, of, e, c, 0, stands, q, w, at);
    let v = meaning::value(q, args[0]);
    lemma_covered_call(q, stands.choosing, e, c);
    lemma_log_value(q, e, c);
    let values = meaning::values_to(q, e, c.args@.len());
    lemma_log_values(q, e, c);
    assert(values[0] == v);
    assert(meaning::log(q, c, values) == logged(None, v));
    let out = logged(None, v);
    assert(!(out is List));
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(w, made, here, out) by {
        assert(worth(w, of.term, here, v));
        lemma_logged_call(w.env, None, v);
        lemma_call_worth(
            w,
            made,
            means::Function::Log { base: None },
            seq![of.term],
            here,
            seq![v],
            out,
        );
    }
}

/// The values of the arguments of a call of `log`.
proof fn lemma_log_values(q: Asked, e: Expr, c: Call)
    requires
        e.says == Says::Call(c),
        c.name@ == "log"@,
    ensures
        meaning::values_to(q, e, c.args@.len()).len() == c.args@.len(),
        forall|i: int|
            0 <= i < c.args@.len() ==> #[trigger] meaning::values_to(q, e, c.args@.len())[i]
                == meaning::value(q, c.args@[i]),
{
    function_names!();
    lemma_call_value(q, e, c);
}

/// `LOG` of two arguments, the first a number the query writes, gives the logarithm
/// of the second to that base.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_log_two(
    l: Lower<'_>,
    args: Seq<Expr>,
    written: Text,
    b: Value,
    of: Val,
    made: Term,
    r: Val,
    stands: Stands,
)
    requires
        args.len() == 2,
        args[0].says matches Says::Number(s) && s@ == written,
        meaning::written_number(written, false) == b,
        b is Int || b is Real,
        gives_expr(l, of, args[1], stands),
        made_call(made, means::Function::Log { base: Some(b) }, seq![of.term]),
        bare_term(made),
        r.term == made,
        r.ty == Ty::Double,
        r.one,
    ensures
        forall|e: Expr| #[trigger] calls(e, "log"@, args) ==> gives_expr(l, r, e, stands),
{
    let cols = cols_of(l.env);
    assert forall|e: Expr| #[trigger] calls(e, "log"@, args) implies gives_expr(
        l,
        r,
        e,
        stands,
    ) by {
        let c = match e.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        if typed(cols, e) {
            lemma_log_typed(cols, e, c);
            lemma_shaped_call(cols, r, e, c);
        }
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, e))]
            fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) ==> {
                &&& stays_worth(w, r.term, at, meaning::value(q, e))
                &&& r.one ==> !(meaning::value(q, e) is List)
            } by {
            if fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) {
                lemma_log_two_at(l, args, written, b, of, made, stands, e, c, q, w, at);
            }
        }
    }
}

/// [`lemma_log_two`] where the call is asked.
#[verifier::spinoff_prover]
proof fn lemma_log_two_at(
    l: Lower<'_>,
    args: Seq<Expr>,
    written: Text,
    b: Value,
    of: Val,
    made: Term,
    stands: Stands,
    e: Expr,
    c: Call,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        args.len() == 2,
        args[0].says matches Says::Number(s) && s@ == written,
        meaning::written_number(written, false) == b,
        b is Int || b is Real,
        gives_expr(l, of, args[1], stands),
        made_call(made, means::Function::Log { base: Some(b) }, seq![of.term]),
        e.says == Says::Call(c),
        calls(e, "log"@, args),
        fits(l, q, w, at),
        covered(q, stands.choosing, e),
        steady(q, stands, e),
    ensures
        stays_worth(w, made, at, meaning::value(q, e)),
        !(meaning::value(q, e) is List),
{
    hide(covered);
    hide(steady);
    hide(typed);
    hide(shaped);
    hide(meaning::value);
    lemma_argument(l, l, of, e, c, 1, stands, q, w, at);
    let v = meaning::value(q, args[1]);
    lemma_covered_call(q, stands.choosing, e, c);
    lemma_log_value(q, e, c);
    let values = meaning::values_to(q, e, c.args@.len());
    lemma_log_values(q, e, c);
    lemma_number_value(q, args[0], written);
    assert(values[0] == b && values[1] == v);
    assert(meaning::writes_number(c, 0));
    lemma_base_is_one(b);
    assert(meaning::log(q, c, values) == logged(Some(b), v));
    let out = logged(Some(b), v);
    assert(!(out is List));
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(w, made, here, out) by {
        assert(worth(w, of.term, here, v));
        lemma_logged_call(w.env, Some(b), v);
        lemma_call_worth(
            w,
            made,
            means::Function::Log { base: Some(b) },
            seq![of.term],
            here,
            seq![v],
            out,
        );
    }
}

/// A number is read as one value.
proof fn lemma_base_is_one(b: Value)
    requires
        b is Int || b is Real,
    ensures
        one(b) == b,
{
}

// `/` ---------------------------------------------------------------------------------
/// What a call of `divide` gives of two values: null for what is none or a list of
/// several.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_divided_call(e: Env, how: Quotient, a: Value, b: Value)
    ensures
        comes_out(
            e,
            means::Function::Divide { result: means::Choice::Set(how) },
            seq![a, b],
            divide(one(a), one(b), how),
        ),
{
    let f = means::Function::Divide { result: means::Choice::Set(how) };
    let (x, y) = (one(a), one(b));
    let given = seq![a, b];
    let args = given.map_values(|v: Value| one(v));
    assert(args =~= seq![x, y]);
    lemma_one_idempotent(a);
    lemma_one_idempotent(b);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, given, false, inner) == Ok::<Value, Stop>(divide(x, y, how)) by {
        reveal(call);
        reveal(function);
        assert(args[0] == x && args[1] == y);
        if x is Missing || y is Missing {
            assert(opentide_semantics::function::some_missing(args));
            lemma_divide_missing(how, x, y);
        } else if x is List || y is List {
            assert(opentide_semantics::function::some_list(args, 0));
            lemma_divide_missing(how, x, y);
        } else {
            assert(!opentide_semantics::function::some_missing(args));
            assert(!opentide_semantics::function::some_list(args, 0));
            assert(opentide_semantics::env::taken(e, means::Choice::Set(how)) == how);
        }
    }
}

/// A missing value, or a list that has not one value, is divided to nothing.
proof fn lemma_divide_missing(how: Quotient, x: Value, y: Value)
    requires
        x is Missing || x is List || y is Missing || y is List,
        one(x) == x,
        one(y) == y,
    ensures
        divide(x, y, how) is Missing,
{
    if x is Missing || x is List {
        assert(opentide_semantics::number::operand(x) is None);
    } else {
        assert(opentide_semantics::number::operand(y) is None);
    }
}

/// A call of `divide` that gives a real is one.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_divide_real_call(first: Term, r: Term, args: Seq<Term>)
    requires
        first.formal() == call_json("divide"@, each(args)),
        plainly(first.formal()),
        put_in(first.formal(), "result"@, formal::Json::Str("real"@), r.formal()),
    ensures
        bare_term(r),
        made_call(r, means::Function::Divide { result: means::Choice::Set(Quotient::Real) }, args),
{
    function_names!();
    reveal_strlit("result");
    reveal_strlit("truncate");
    reveal_strlit("real");
    reveal_strlit("floor");
    reveal_strlit("call");
    reveal_strlit("args");
    reveal_strlit("lists");
    reveal_strlit("field");
    reveal_strlit("const");
    reveal_strlit("bool");
    reveal_strlit("row");
    lemma_calls("divide"@, each(args));
    lemma_one_option(
        first.formal(),
        "divide"@,
        each(args),
        "result"@,
        formal::Json::Str("real"@),
        r.formal(),
    );
    assert(get(r.formal(), "bool"@) is None);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::Divide {
        result: means::Choice::Set(Quotient::Real),
    }) && terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "divide"@, each(args), x);
        reveal(opentide_semantics::form::function_form);
        reveal(opentide_semantics::form::divide_form);
        assert(opentide_semantics::form::divide_form(
            opentide_semantics::form::readers(deep),
            r.formal(),
        ) is Some);
        assert(Quotient::Real.word() == opentide_semantics::json::value_of(
            formal::Json::Str("real"@),
        ));
        assert(opentide_semantics::form::word_of::<Quotient>(formal::Json::Str("real"@)) == Some(
            Quotient::Real,
        ));
    }
}

/// A call of `divide` that cuts toward zero says no more than its function.
pub(super) proof fn lemma_divide_truncate_bare(first: Term, r: Term, args: Seq<Term>)
    requires
        first.formal() == call_json("divide"@, each(args)),
        plainly(first.formal()),
        put_in(first.formal(), "result"@, formal::Json::Str("truncate"@), r.formal()),
    ensures
        bare_term(r),
        made_call(
            r,
            means::Function::Divide { result: means::Choice::Set(Quotient::Truncate) },
            args,
        ),
{
    reveal_strlit("bool");
    reveal_strlit("result");
    lemma_calls("divide"@, each(args));
    assert(get(r.formal(), "bool"@) is None);
    lemma_divide_call(first, r, args);
}

/// A term that reads as another is worth what it is, at one place.
proof fn lemma_same_worth_here(w: World, of: Term, r: Term, here: Scope, v: Value)
    requires
        worth(w, of, here, v),
        r.formal() == of.formal(),
    ensures
        worth(w, r, here, v),
{
}

/// The two terms of a quotient, each worth its value, make a term worth the quotient.
pub(super) proof fn lemma_divided_term(
    first: Term,
    term: Term,
    left: Val,
    right: Val,
    l: Term,
    r: Term,
    how: Quotient,
)
    requires
        l.formal() == left.term.formal(),
        r.formal() == right.term.formal(),
        bare_term(term),
        made_call(term, means::Function::Divide { result: means::Choice::Set(how) }, seq![l, r]),
    ensures
        forall|w: World, at: Scope, a: Value, b: Value|
            #![trigger stays_worth(w, left.term, at, a), stays_worth(w, right.term, at, b)]
            stays_worth(w, left.term, at, a) && stays_worth(w, right.term, at, b) ==> stays_worth(
                w,
                term,
                at,
                divide(one(a), one(b), how),
            ),
        forall|w: World, here: Scope, a: Value, b: Value|
            #![trigger worth(w, left.term, here, a), worth(w, right.term, here, b)]
            worth(w, left.term, here, a) && worth(w, right.term, here, b) ==> worth(
                w,
                term,
                here,
                divide(one(a), one(b), how),
            ),
{
    assert forall|w: World, here: Scope, a: Value, b: Value|
        worth(w, left.term, here, a) && worth(w, right.term, here, b) implies #[trigger] worth(
        w,
        term,
        here,
        divide(one(a), one(b), how),
    ) by {
        lemma_same_worth_here(w, left.term, l, here, a);
        lemma_same_worth_here(w, right.term, r, here, b);
        lemma_divided_call(w.env, how, a, b);
        lemma_call_worth(
            w,
            term,
            means::Function::Divide { result: means::Choice::Set(how) },
            seq![l, r],
            here,
            seq![a, b],
            divide(one(a), one(b), how),
        );
    }
    assert forall|w: World, at: Scope, a: Value, b: Value|
        stays_worth(w, left.term, at, a) && stays_worth(
            w,
            right.term,
            at,
            b,
        ) implies #[trigger] stays_worth(w, term, at, divide(one(a), one(b), how)) by {
        lemma_same_worth(w, left.term, l, at, a);
        lemma_same_worth(w, right.term, r, at, b);
        lemma_divided_call(w.env, how, a, b);
        lemma_binary_worth(
            w,
            term,
            means::Function::Divide { result: means::Choice::Set(how) },
            l,
            r,
            at,
            a,
            b,
            divide(one(a), one(b), how),
        );
    }
}

/// Whether a value is a whole number, or none.
pub(super) open spec fn whole_one(v: Value) -> bool {
    whole_or_none(v)
}

/// What the test of a value against a whole number says.
pub(super) open spec fn eq_truth(v: Value, n: int) -> Truth {
    match one(v) {
        Value::Int(m) => if m == n {
            Truth::True
        } else {
            Truth::False
        },
        _ => Truth::Unknown,
    }
}

/// The quotient of two values that are whole numbers, or none: the smallest number of
/// its type by -1 is itself.
pub(super) open spec fn whole_value(least: int, a: Value, b: Value) -> Value {
    let (x, y) = (one(a), one(b));
    if y == Value::Int(-1) && x == Value::Int(least) {
        x
    } else {
        divide(x, y, Quotient::Truncate)
    }
}

/// What a test of a value against a whole number says, as `meaning` reads it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_eq_truth(w: World, v: Value, n: int)
    requires
        whole_one(v),
    ensures
        compared_any(w.env, w.module.tokenizers, means::Op::Eq, v, seq![Value::Int(n)]) == eq_truth(
            v,
            n,
        ),
{
    let vs = seq![Value::Int(n)];
    let t = compare(
        w.env,
        w.module.tokenizers,
        plain(means::Op::Eq, Case::Exact),
        unlisted(v),
        unlisted(Value::Int(n)),
    );
    assert(vs.map_values(compared_to(w.env, w.module.tokenizers, means::Op::Eq, v)) =~= seq![t]);
    lemma_any_one(t);
    assert(one(unlisted(Value::Int(n))) == Value::Int(n));
    if one(v) is Int {
        let m = one(v)->Int_0;
        lemma_one_idempotent(v);
        assert(unlisted(v) == v);
        assert(one(unlisted(v)) == one(v));
        assert(key(Value::Int(m)) == Key::Number(m * two_to(1074)));
        assert(key(Value::Int(n)) == Key::Number(n * two_to(1074)));
        assert(two_to(1074) > 0) by {
            lemma_two_to_positive(1074);
        }
        if m != n {
            assert(m * two_to(1074) != n * two_to(1074)) by (nonlinear_arith)
                requires
                    m != n,
                    two_to(1074) > 0,
            ;
        }
    } else if one(v) is List {
        assert(unlisted(v) == Value::Missing);
    }
}

/// Two to a power is above 0.
proof fn lemma_two_to_positive(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_two_to_positive((n - 1) as nat);
    }
}

/// A choice of two terms is worth the first where its case holds, and the second
/// where it does not.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_choose_else_one(
    w: World,
    r: Term,
    there: Predicate,
    found: Term,
    other: Term,
    here: Scope,
    holds: bool,
    v: Value,
    u: Value,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Choose(ps, otherwise) && cases_say(
                seq![(there, found)],
                ps,
            ) && match otherwise {
                Some(y) => says_term(other.formal(), *y),
                None => false,
            }),
        forall|p: means::Predicate| #[trigger] says(there.formal(), p) ==> tells(w, p, here, holds),
        holds ==> worth(w, found, here, v),
        !holds ==> worth(w, other, here, u),
    ensures
        worth(
            w,
            r,
            here,
            if holds {
                v
            } else {
                u
            },
        ),
{
    let out = if holds {
        v
    } else {
        u
    };
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        here,
        out,
    ) by {
        let ps = x->Choose_0;
        let y = x->Choose_1->Some_0;
        assert(seq![(there, found)][0] == (there, found));
        assert(says(there.formal(), ps[0].0));
        assert(says_term(found.formal(), ps[0].1));
        assert(tells(w, ps[0].0, here, holds));
        if holds {
            assert(gives(w, ps[0].1, here, v));
        } else {
            assert(gives(w, *y, here, u));
        }
        reveal(tells);
        reveal(gives);
        assert forall|h: Scope| #[trigger] alike(h, here) implies (term(w, x, h) matches Ok(z) && z
            == out) by {
            let first = h.part(0);
            assert(alike(first, here));
            assert(pred(w, ps[0].0, first) matches Ok(t) && (t is True <==> holds));
            assert(ps.len() == 1);
            opentide_semantics::spelled::lemma_case(w, ps, h, 1);
            opentide_semantics::spelled::lemma_case(w, ps, h, 0);
            opentide_semantics::spelled::lemma_choose(w, ps, x->Choose_1, h);
            assert(alike(h.part(1), here));
        }
    }
}

/// What a choice between the smallest number and a quotient is worth.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_wrap_choice(
    left: Val,
    right: Val,
    least: i64,
    other: Term,
    asked: Predicate,
    least_term: Term,
    both: Seq<Predicate>,
    r: Term,
)
    requires
        both.len() == 2,
        forall|p: means::Predicate| #[trigger]
            says(asked.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                both,
                ps,
            )),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Choose(ps, otherwise) && cases_say(
                seq![(asked, least_term)],
                ps,
            ) && match otherwise {
                Some(y) => says_term(other.formal(), *y),
                None => false,
            }),
        plainly(r.formal()),
        get(r.formal(), "const"@) is None,
        get(r.formal(), "field"@) is None,
        get(r.formal(), "bool"@) is None,
        forall|w: World, at: Scope| #[trigger] worth(w, least_term, at, Value::Int(least as int)),
        forall|w: World, here: Scope, a: Value, b: Value|
            #![trigger worth(w, left.term, here, a), worth(w, right.term, here, b)]
            worth(w, left.term, here, a) && worth(w, right.term, here, b) ==> worth(
                w,
                other,
                here,
                divide(one(a), one(b), Quotient::Truncate),
            ),
        forall|w: World, here: Scope, v: Value|
            #![trigger worth(w, left.term, here, v)]
            worth(w, left.term, here, v) && whole_one(v) ==> forall|p: means::Predicate| #[trigger]
                says(both[0].formal(), p) ==> comes_to(w, p, here, only(eq_truth(v, least as int))),
        forall|w: World, here: Scope, v: Value|
            #![trigger worth(w, right.term, here, v)]
            worth(w, right.term, here, v) && whole_one(v) ==> forall|p: means::Predicate|
             #[trigger]
                says(both[1].formal(), p) ==> comes_to(w, p, here, only(eq_truth(v, -1int))),
    ensures
        bare_term(r),
        forall|w: World, here: Scope, a: Value, b: Value|
            #![trigger worth(w, left.term, here, a), worth(w, right.term, here, b)]
            worth(w, left.term, here, a) && worth(w, right.term, here, b) && whole_one(a)
                && whole_one(b) ==> worth(w, r, here, whole_value(least as int, a, b)),
{
    assert forall|w: World, here: Scope, a: Value, b: Value|
        worth(w, left.term, here, a) && worth(w, right.term, here, b) && whole_one(a) && whole_one(
            b,
        ) implies #[trigger] worth(w, r, here, whole_value(least as int, a, b)) by {
        let t0 = eq_truth(a, least as int);
        let t1 = eq_truth(b, -1int);
        let holds = all(seq![t0, t1]) is True;
        assert forall|p: means::Predicate| #[trigger] says(asked.formal(), p) implies tells(
            w,
            p,
            here,
            holds,
        ) by {
            let ps = p->All_0;
            assert(says(both[0].formal(), ps[0]));
            assert(says(both[1].formal(), ps[1]));
            assert forall|i: int| 0 <= i < ps.len() implies comes_to(
                w,
                #[trigger] ps[i],
                here,
                only(seq![t0, t1][i]),
            ) by {
                if i == 0 {
                } else {
                }
            }
            lemma_all_only(w, ps, here, seq![t0, t1]);
            lemma_only_tells(w, p, here, all(seq![t0, t1]));
        }
        lemma_wrap_value(a, b, least as int);
        lemma_choose_else_one(
            w,
            r,
            asked,
            least_term,
            other,
            here,
            holds,
            Value::Int(least as int),
            divide(one(a), one(b), Quotient::Truncate),
        );
    }
}

/// The quotient is the smallest number exactly where both sides are the numbers.
proof fn lemma_wrap_value(a: Value, b: Value, least: int)
    requires
        whole_one(a),
        whole_one(b),
    ensures
        (all(seq![eq_truth(a, least), eq_truth(b, -1int)]) is True) == (one(b) == Value::Int(-1)
            && one(a) == Value::Int(least)),
        all(seq![eq_truth(a, least), eq_truth(b, -1int)]) is True ==> whole_value(least, a, b)
            == Value::Int(least),
        !(all(seq![eq_truth(a, least), eq_truth(b, -1int)]) is True) ==> whole_value(least, a, b)
            == divide(one(a), one(b), Quotient::Truncate),
{
    let s = seq![eq_truth(a, least), eq_truth(b, -1int)];
    assert(s[0] == eq_truth(a, least) && s[1] == eq_truth(b, -1int));
    if all(s) is True {
        assert(!s.contains(Truth::False) && !s.contains(Truth::Unknown));
        assert(s[0] is True && s[1] is True);
    }
    if one(b) == Value::Int(-1) && one(a) == Value::Int(least) {
        assert(s[0] is True && s[1] is True);
        assert(!s.contains(Truth::False) && !s.contains(Truth::Unknown)) by {
            assert forall|i: int| 0 <= i < s.len() implies s[i] is True by {
                if i == 0 {
                } else {
                }
            }
        }
    }
}

/// What the numbers that the query writes say of the values of the two sides.
pub(super) open spec fn written_ints(left: Val, right: Val, a: Value, b: Value) -> bool {
    &&& int_of(left) matches Some(n) ==> a == Value::Int(n)
    &&& int_of(right) matches Some(n) ==> b == Value::Int(n)
}

/// Where a side is a number that is not the smallest one, or the other is not -1, the
/// quotient is the sides divided.
pub(super) proof fn lemma_told_apart(left: Val, right: Val, least: int, a: Value, b: Value)
    requires
        (int_of(left) matches Some(n) && n != least) || (int_of(right) matches Some(n) && n
            != -1int),
        written_ints(left, right, a, b),
    ensures
        whole_value(least, a, b) == divide(one(a), one(b), Quotient::Truncate),
{
    assert(one(Value::Int(0)) == Value::Int(0));
    if int_of(left) is Some {
        let n = int_of(left)->0;
        assert(one(a) == Value::Int(n));
    }
    if int_of(right) is Some {
        let n = int_of(right)->0;
        assert(one(b) == Value::Int(n));
    }
}

/// The quotient of two sides written once is worth what the sides give.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_whole_bound(
    first: Val,
    second: Val,
    sides: Seq<Val>,
    held: Seq<(String, Term)>,
    body: Term,
    r: Term,
    least: int,
)
    requires
        held_as(seq![first, second], sides, held),
        bare_term(body),
        forall|w: World, here: Scope, a: Value, b: Value|
            #![trigger worth(w, sides[0].term, here, a), worth(w, sides[1].term, here, b)]
            worth(w, sides[0].term, here, a) && worth(w, sides[1].term, here, b) && whole_one(a)
                && whole_one(b) ==> worth(w, body, here, whole_value(least, a, b)),
        plainly(body.formal()) ==> plainly(r.formal()),
        get(body.formal(), "const"@) is None && get(body.formal(), "field"@) is None ==> get(
            r.formal(),
            "const"@,
        ) is None && get(r.formal(), "field"@) is None,
        get(body.formal(), "bool"@) is None ==> get(r.formal(), "bool"@) is None,
        forall|w: World, at: Scope, kept: Seq<Value>, v: Value| #[trigger]
            premises(w, body, held, at, kept, v) ==> stays_worth(w, r, at, v),
    ensures
        bare_term(r),
        forall|w: World, at: Scope, a: Value, b: Value|
            #![trigger stays_worth(w, first.term, at, a), stays_worth(w, second.term, at, b)]
            stays_worth(w, first.term, at, a) && stays_worth(w, second.term, at, b) && plainly(
                first.term.formal(),
            ) && plainly(second.term.formal()) && whole_one(a) && whole_one(b) ==> stays_worth(
                w,
                r,
                at,
                whole_value(least, a, b),
            ),
{
    assert forall|w: World, at: Scope, a: Value, b: Value|
        stays_worth(w, first.term, at, a) && stays_worth(w, second.term, at, b) && plainly(
            first.term.formal(),
        ) && plainly(second.term.formal()) && whole_one(a) && whole_one(
            b,
        ) implies #[trigger] stays_worth(w, r, at, whole_value(least, a, b)) by {
        let values = seq![a, b];
        let of = seq![first, second];
        assert forall|i: int| 0 <= i < of.len() implies plainly((#[trigger] of[i]).term.formal())
            && stays_worth(w, of[i].term, at, values[i]) by {
            if i == 0 {
                assert(of[0] == first && values[0] == a);
            } else {
                assert(of[1] == second && values[1] == b);
            }
        }
        let kept = lemma_held(w, at, of, sides, held, values);
        let v = whole_value(least, a, b);
        assert forall|here: Scope|
            elsewhere(here, at) && holding(here, held, kept) implies #[trigger] worth(
            w,
            body,
            here,
            v,
        ) by {
            assert(worth(w, sides[0].term, here, values[0]));
            assert(worth(w, sides[1].term, here, values[1]));
        }
        assert forall|k: int| 0 <= k < held.len() implies (#[trigger] held[k]).0@.len() > 0 by {
            reveal_strlit("once");
            let i = choose|i: int|
                0 <= i < of.len() && held[k].0@ == once_name(i) && held[k].1.formal() == (
                #[trigger] of[i]).term.formal();
            assert(held[k].0@ == once_name(i));
            assert(once_name(i).len() >= 4);
        }
        assert(premises(w, body, held, at, kept, v));
    }
}

/// What a quotient that is open between a whole one and a real one is worth.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_open_bound(
    first: Val,
    other: Val,
    sides: Seq<Val>,
    held: Seq<(String, Term)>,
    truncated: Term,
    quotient: Term,
    open: Term,
    r: Term,
    why: Unknown,
)
    requires
        held_as(seq![first, other], sides, held),
        bare_term(open),
        forall|x: means::Term| #[trigger]
            says_term(open.formal(), x) ==> (x matches means::Term::Open(of) && term_opens(
                of,
                why,
                truncated.formal(),
                quotient.formal(),
            )),
        forall|w: World, here: Scope, a: Value, b: Value|
            #![trigger worth(w, sides[0].term, here, a), worth(w, sides[1].term, here, b)]
            worth(w, sides[0].term, here, a) && worth(w, sides[1].term, here, b) && whole_one(a)
                && whole_one(b) ==> worth(w, truncated, here, whole_value(i64::MIN as int, a, b)),
        forall|w: World, here: Scope, a: Value, b: Value|
            #![trigger worth(w, sides[0].term, here, a), worth(w, sides[1].term, here, b)]
            worth(w, sides[0].term, here, a) && worth(w, sides[1].term, here, b) ==> worth(
                w,
                quotient,
                here,
                divide(one(a), one(b), Quotient::Real),
            ),
        plainly(open.formal()) ==> plainly(r.formal()),
        get(open.formal(), "const"@) is None && get(open.formal(), "field"@) is None ==> get(
            r.formal(),
            "const"@,
        ) is None && get(r.formal(), "field"@) is None,
        get(open.formal(), "bool"@) is None ==> get(r.formal(), "bool"@) is None,
        forall|w: World, at: Scope, kept: Seq<Value>, v: Value| #[trigger]
            premises(w, open, held, at, kept, v) ==> stays_worth(w, r, at, v),
    ensures
        bare_term(r),
        forall|w: World, at: Scope, a: Value, b: Value|
            #![trigger stays_worth(w, first.term, at, a), stays_worth(w, other.term, at, b)]
            stays_worth(w, first.term, at, a) && stays_worth(w, other.term, at, b) && plainly(
                first.term.formal(),
            ) && plainly(other.term.formal()) && (second(w.env, why.name()) || (whole_one(a)
                && whole_one(b))) ==> stays_worth(w, r, at, open_value(w, why.name(), a, b)),
{
    assert forall|w: World, at: Scope, a: Value, b: Value|
        stays_worth(w, first.term, at, a) && stays_worth(w, other.term, at, b) && plainly(
            first.term.formal(),
        ) && plainly(other.term.formal()) && (second(w.env, why.name()) || (whole_one(a)
            && whole_one(b))) implies #[trigger] stays_worth(
        w,
        r,
        at,
        open_value(w, why.name(), a, b),
    ) by {
        let values = seq![a, b];
        let of = seq![first, other];
        assert forall|i: int| 0 <= i < of.len() implies plainly((#[trigger] of[i]).term.formal())
            && stays_worth(w, of[i].term, at, values[i]) by {
            if i == 0 {
                assert(of[0] == first && values[0] == a);
            } else {
                assert(of[1] == other && values[1] == b);
            }
        }
        let kept = lemma_held(w, at, of, sides, held, values);
        let v = open_value(w, why.name(), a, b);
        assert forall|here: Scope|
            elsewhere(here, at) && holding(here, held, kept) implies #[trigger] worth(
            w,
            open,
            here,
            v,
        ) by {
            assert(worth(w, sides[0].term, here, values[0]));
            assert(worth(w, sides[1].term, here, values[1]));
            lemma_open_worth(w, open, why, truncated, quotient, here, v);
        }
        assert forall|k: int| 0 <= k < held.len() implies (#[trigger] held[k]).0@.len() > 0 by {
            reveal_strlit("once");
            let i = choose|i: int|
                0 <= i < of.len() && held[k].0@ == once_name(i) && held[k].1.formal() == (
                #[trigger] of[i]).term.formal();
            assert(held[k].0@ == once_name(i));
            assert(once_name(i).len() >= 4);
        }
        assert(premises(w, open, held, at, kept, v));
    }
}

/// What a quotient is where the mapping decides: a real one, or one of whole numbers.
pub(super) open spec fn open_value(w: World, name: Text, a: Value, b: Value) -> Value {
    if second(w.env, name) {
        divide(one(a), one(b), Quotient::Real)
    } else {
        whole_value(i64::MIN as int, a, b)
    }
}

/// A term that is open between two is worth what the one that is taken is.
#[verifier::spinoff_prover]
proof fn lemma_open_worth(
    w: World,
    r: Term,
    why: Unknown,
    first: Term,
    other: Term,
    at: Scope,
    v: Value,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Open(of) && term_opens(
                of,
                why,
                first.formal(),
                other.formal(),
            )),
        if second(w.env, why.name()) {
            worth(w, other, at, v)
        } else {
            worth(w, first, at, v)
        },
    ensures
        worth(w, r, at, v),
{
    broadcast use lemma_open_term;

    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        let open = x->Open_0;
        let all = open.candidates->0;
        reveal(gives);
        assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(
            u,
        ) && u == v) by {
            let nth = (w.env.opened)(why.name()).nth;
            if second(w.env, why.name()) {
                assert(gives(w, all[1], at, v));
                assert(term(w, x, here) == term(w, all[1], here));
            } else {
                assert(gives(w, all[0], at, v));
                assert(term(w, x, here) == term(w, all[0], here));
            }
        }
    }
}

/// What the lowering does of a quotient, by its type: a real one, a whole one by the
/// smallest number of a type, or one that the mapping decides.
pub(super) open spec fn over_value(
    ty: Ty,
    left: Val,
    right: Val,
    w: World,
    a: Value,
    b: Value,
) -> Value {
    if ty is Double {
        divide(one(a), one(b), Quotient::Real)
    } else if ty is Int {
        whole_value(-0x8000_0000int, a, b)
    } else if ty is Long {
        whole_value(i64::MIN as int, a, b)
    } else if left.ty is Double || right.ty is Double {
        divide(one(a), one(b), Quotient::Real)
    } else if !(left.ty is Unknown) && !(right.ty is Unknown) {
        whole_value(i64::MIN as int, a, b)
    } else {
        open_value(w, open_name("whole_numbers"@, Some(undecided_names(left, right))), a, b)
    }
}

/// What the values have to be for a quotient to be of whole numbers.
pub(super) open spec fn over_premise(
    ty: Ty,
    left: Val,
    right: Val,
    w: World,
    a: Value,
    b: Value,
) -> bool {
    if ty is Double {
        true
    } else if !(ty is Int) && !(ty is Long) && (left.ty is Double || right.ty is Double) {
        true
    } else if ty is Int || ty is Long || (!(left.ty is Unknown) && !(right.ty is Unknown)) {
        whole_one(a) && whole_one(b)
    } else {
        second(w.env, open_name("whole_numbers"@, Some(undecided_names(left, right)))) || (
        whole_one(a) && whole_one(b))
    }
}

/// The contract of the term of a quotient.
pub(super) open spec fn quotient_claim(left: Val, right: Val, ty: Ty, r: Val) -> bool {
    forall|w: World, at: Scope, a: Value, b: Value|
        #![trigger stays_worth(w, left.term, at, a), stays_worth(w, right.term, at, b)]
        stays_worth(w, left.term, at, a) && stays_worth(w, right.term, at, b) && plainly(
            left.term.formal(),
        ) && plainly(right.term.formal()) && written_ints(left, right, a, b) && over_premise(
            ty,
            left,
            right,
            w,
            a,
            b,
        ) ==> stays_worth(w, r.term, at, over_value(ty, left, right, w, a, b))
}

/// A real quotient is the claim.
pub(super) proof fn lemma_claim_real(left: Val, right: Val, ty: Ty, r: Val)
    requires
        ty is Double || (!(ty is Int) && !(ty is Long) && (left.ty is Double
            || right.ty is Double)),
        forall|w: World, at: Scope, a: Value, b: Value|
            #![trigger stays_worth(w, left.term, at, a), stays_worth(w, right.term, at, b)]
            stays_worth(w, left.term, at, a) && stays_worth(w, right.term, at, b) ==> stays_worth(
                w,
                r.term,
                at,
                divide(one(a), one(b), Quotient::Real),
            ),
    ensures
        quotient_claim(left, right, ty, r),
{
}

/// A whole quotient is the claim.
pub(super) proof fn lemma_claim_whole(left: Val, right: Val, ty: Ty, r: Val, least: int)
    requires
        !(ty is Double),
        ty is Int || ty is Long || (!(left.ty is Double) && !(right.ty is Double) && !(
        left.ty is Unknown) && !(right.ty is Unknown)),
        least == if ty is Int {
            -0x8000_0000int
        } else {
            i64::MIN as int
        },
        forall|w: World, at: Scope, a: Value, b: Value|
            #![trigger stays_worth(w, left.term, at, a), stays_worth(w, right.term, at, b)]
            stays_worth(w, left.term, at, a) && stays_worth(w, right.term, at, b) && plainly(
                left.term.formal(),
            ) && plainly(right.term.formal()) && whole_one(a) && whole_one(b) && written_ints(
                left,
                right,
                a,
                b,
            ) ==> stays_worth(w, r.term, at, whole_value(least, a, b)),
    ensures
        quotient_claim(left, right, ty, r),
{
}

/// What the term of a quotient is worth where the mapping decides whether the sides are
/// whole numbers.
pub(super) open spec fn open_claim(left: Val, right: Val, r: Term) -> bool {
    forall|w: World, at: Scope, a: Value, b: Value|
        #![trigger stays_worth(w, left.term, at, a), stays_worth(w, right.term, at, b)]
        stays_worth(w, left.term, at, a) && stays_worth(w, right.term, at, b) && plainly(
            left.term.formal(),
        ) && plainly(right.term.formal()) && (second(
            w.env,
            open_name("whole_numbers"@, Some(undecided_names(left, right))),
        ) || (whole_one(a) && whole_one(b))) ==> stays_worth(
            w,
            r,
            at,
            open_value(w, open_name("whole_numbers"@, Some(undecided_names(left, right))), a, b),
        )
}

/// A quotient that the mapping decides is the claim.
pub(super) proof fn lemma_claim_open(left: Val, right: Val, ty: Ty, r: Val)
    requires
        !(ty is Double),
        !(ty is Int),
        !(ty is Long),
        !(left.ty is Double) && !(right.ty is Double),
        left.ty is Unknown || right.ty is Unknown,
        open_claim(left, right, r.term),
    ensures
        quotient_claim(left, right, ty, r),
{
}

/// The name of the open value of the whole numbers, in the words of `meaning` and of the
/// lowering.
pub(super) proof fn lemma_open_names(names: Text)
    ensures
        "esql:whole_numbers:"@ + names == open_name("whole_numbers"@, Some(names)),
{
    reveal_strlit("esql:whole_numbers:");
    reveal_strlit("esql");
    reveal_strlit("whole_numbers");
    let head = "esql"@.push(':') + "whole_numbers"@;
    assert("esql:whole_numbers:"@ =~= head.push(':'));
    assert("esql:whole_numbers:"@ + names =~= head.push(':') + names);
}

/// A quotient is no list.
proof fn lemma_divide_not_list(a: Value, b: Value, how: Quotient)
    ensures
        !(divide(a, b, how) is List),
{
}

/// The quotient of whole numbers is no list.
proof fn lemma_whole_not_list(least: int, a: Value, b: Value)
    ensures
        !(whole_value(least, a, b) is List),
{
    lemma_divide_not_list(one(a), one(b), Quotient::Truncate);
}

/// What the answer of a quotient is where a side is none or a list.
proof fn lemma_quotient_missing(a: Value, b: Value, how: Quotient)
    requires
        one(a) is Missing || one(a) is List || one(b) is Missing || one(b) is List,
    ensures
        divide(one(a), one(b), how) is Missing,
        whole_value(i64::MIN as int, a, b) is Missing,
        whole_value(-0x8000_0000int, a, b) is Missing,
{
    let (x, y) = (one(a), one(b));
    lemma_one_idempotent(a);
    lemma_one_idempotent(b);
    if x is Missing || x is List {
        assert(opentide_semantics::number::operand(x) is None);
    } else {
        assert(opentide_semantics::number::operand(y) is None);
    }
}

/// What `meaning` has for the quotient of a step is what the lowering writes.
#[verifier::spinoff_prover]
proof fn lemma_over_value(
    q: Asked,
    w: World,
    left: Val,
    rv: Val,
    a: Value,
    name_a: Text,
    b: Value,
    name_b: Text,
)
    requires
        q.env == w.env,
        !(left.ty is Other),
        !(rv.ty is Other),
        left.ty is Unknown ==> name_a == side_name(left),
        rv.ty is Unknown ==> name_b == side_name(rv),
        ({
            let t = meaning::joined_type(left.ty, rv.ty);
            let how = meaning::quotient(q.env, left.ty, rv.ty, name_a, name_b);
            let raw = divide(one(a), one(b), how);
            &&& !(how is Truncate && meaning::wraps(t, one(a), one(b))) ==> meaning::narrow(t, raw)
                == raw
            &&& how is Truncate ==> whole_one(a) && whole_one(b)
            &&& t is Int ==> one(a) != Value::Int(i64::MIN as int)
            &&& t is Int || t is Long || t is Double || t is Unknown
        }),
    ensures
        ({
            let ty = meaning::joined_type(left.ty, rv.ty);
            &&& over_premise(ty, left, rv, w, a, b)
            &&& meaning::operate(q, Sign::Over, a, left.ty, name_a, b, rv.ty, name_b) == over_value(
                ty,
                left,
                rv,
                w,
                a,
                b,
            )
            &&& !(over_value(ty, left, rv, w, a, b) is List)
        }),
{
    reveal(meaning::operate);
    lemma_one_idempotent(a);
    lemma_one_idempotent(b);
    let (ta, tb) = (left.ty, rv.ty);
    let ty = meaning::joined_type(ta, tb);
    let (x, y) = (one(a), one(b));
    let how = meaning::quotient(q.env, ta, tb, name_a, name_b);
    lemma_divide_not_list(x, y, Quotient::Real);
    lemma_whole_not_list(i64::MIN as int, a, b);
    lemma_whole_not_list(-0x8000_0000int, a, b);
    if ta is Unknown || tb is Unknown {
        reveal_strlit("/");
        let names = if ta is Unknown && tb is Unknown {
            name_a + "/"@ + name_b
        } else if ta is Unknown {
            name_a
        } else {
            name_b
        };
        assert(names =~= undecided_names(left, rv));
        lemma_open_names(names);
    }
    if x is Missing || y is Missing || x is List || y is List {
        lemma_quotient_missing(a, b, how);
        lemma_quotient_missing(a, b, Quotient::Real);
        assert(meaning::operate(q, Sign::Over, a, ta, name_a, b, tb, name_b) == Value::Missing);
    }
}

/// What a quotient step says of its types and values, in one question.
#[verifier::spinoff_prover]
proof fn lemma_over_facts(q: Asked, stands: Stands, e: Expr, m: int, next: Expr)
    requires
        chain_step(e, m, Sign::Over, next),
        covered(q, stands.choosing, e),
        steady(q, stands, e),
    ensures
        ({
            let ta = meaning::chain_type(q.cols, e, m as nat);
            let tb = meaning::type_of(q.cols, next);
            let name_a = if m == 0 {
                meaning::operand_name(q.cols, step_first(e))
            } else {
                "?"@
            };
            let name_b = meaning::operand_name(q.cols, next);
            let a = meaning::chain_value(q, e, m as nat);
            let b = meaning::value(q, next);
            let t = meaning::joined_type(ta, tb);
            let how = meaning::quotient(q.env, ta, tb, name_a, name_b);
            let raw = divide(one(a), one(b), how);
            &&& !(how is Truncate && meaning::wraps(t, one(a), one(b))) ==> meaning::narrow(t, raw)
                == raw
            &&& how is Truncate ==> whole_one(a) && whole_one(b)
            &&& t is Int ==> one(a) != Value::Int(i64::MIN as int)
            &&& t is Int || t is Long || t is Double || t is Unknown
        }),
{
    reveal_with_fuel(everywhere, 2);
    lemma_step_facts(q, stands.choosing, stands, e, m, Sign::Over, next);
    let (first, rest) = match e.says {
        Says::Chain(f, rr) => (*f, rr@),
        _ => arbitrary(),
    };
    assert(agrees_chain(q, e));
    assert(agrees_range(q, e));
    let (sign0, next0) = step_at(rest, m);
    assert(sign0 == Sign::Over && next0 == next);
}

/// What the two sides of a quotient step are, and what the lowering knows of them.
#[verifier::spinoff_prover]
proof fn lemma_over_sides(
    l: Lower<'_>,
    left: Val,
    rv: Val,
    e: Expr,
    m: int,
    next: Expr,
    stands: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        chain_step(e, m, Sign::Over, next),
        proved(e),
        gives_chain(l, left, e, m, stands),
        gives_expr(l, rv, next, stands),
        fits(l, q, w, at),
        covered(q, stands.choosing, e),
        steady(q, stands, e),
    ensures
        left.ty == meaning::chain_type(q.cols, e, m as nat),
        rv.ty == meaning::type_of(q.cols, next),
        left.ty is Unknown ==> (if m == 0 {
            meaning::operand_name(q.cols, step_first(e))
        } else {
            "?"@
        }) == side_name(left),
        rv.ty is Unknown ==> meaning::operand_name(q.cols, next) == side_name(rv),
        written_ints(left, rv, meaning::chain_value(q, e, m as nat), meaning::value(q, next)),
{
    reveal_with_fuel(everywhere, 2);
    lemma_step_facts(q, stands.choosing, stands, e, m, Sign::Over, next);
    let cols = cols_of(l.env);
    let (first, rest) = match e.says {
        Says::Chain(f, rr) => (*f, rr@),
        _ => arbitrary(),
    };
    assert(typed(cols, e));
    assert(typed(cols, next));
    assert(agrees_read(e));
    assert(!written_only(next));
    assert(shaped(cols, rv, next));
    if m == 0 {
        assert(shaped(cols, left, first));
        assert(meaning::chain_value(q, e, 0) == meaning::value(q, first));
        if int_of(left) is Some {
            lemma_whole_value(q, first, int_of(left)->0);
        }
    } else {
        assert(column_in(left.term) is None && const_of(left.term) is None);
    }
    if int_of(rv) is Some {
        lemma_whole_value(q, next, int_of(rv)->0);
    }
}

/// The same of one question.
#[verifier::spinoff_prover]
proof fn lemma_over_question(
    l: Lower<'_>,
    left: Val,
    rv: Val,
    r: Val,
    e: Expr,
    m: int,
    next: Expr,
    stands: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        chain_step(e, m, Sign::Over, next),
        proved(e),
        gives_chain(l, left, e, m, stands),
        gives_expr(l, rv, next, stands),
        r.ty == lowered_sum(left.ty, rv.ty),
        r.one,
        quotient_claim(left, rv, r.ty, r),
        fits(l, q, w, at),
        covered(q, stands.choosing, e),
        steady(q, stands, e),
    ensures
        stays_worth(w, r.term, at, meaning::chain_value(q, e, (m + 1) as nat)),
        r.one ==> !(meaning::chain_value(q, e, (m + 1) as nat) is List),
{
    hide(covered);
    hide(steady);
    hide(proved);
    lemma_over_values(l, left, rv, e, m, Sign::Over, next, stands, q, w, at);
    lemma_over_sides(l, left, rv, e, m, next, stands, q, w, at);
    lemma_over_facts(q, stands, e, m, next);
    lemma_side_facts(l, left, e, m, stands, q, w, at);
    lemma_next_facts(l, rv, e, m, Sign::Over, next, stands, q, w, at);
    let a = meaning::chain_value(q, e, m as nat);
    let b = meaning::value(q, next);
    let name_a = if m == 0 {
        meaning::operand_name(q.cols, step_first(e))
    } else {
        "?"@
    };
    let name_b = meaning::operand_name(q.cols, next);
    assert(q.env == w.env);
    lemma_over_value(q, w, left, rv, a, name_a, b, name_b);
    lemma_step_facts(q, stands.choosing, stands, e, m, Sign::Over, next);
    assert(r.ty == meaning::joined_type(left.ty, rv.ty));
    let v = over_value(r.ty, left, rv, w, a, b);
    assert(meaning::chain_value(q, e, (m + 1) as nat) == v);
    assert(stays_worth(w, left.term, at, a));
    assert(stays_worth(w, rv.term, at, b));
    assert(over_premise(r.ty, left, rv, w, a, b));
    assert(stays_worth(w, r.term, at, v));
}

/// The types of a step of a chain that divides.
#[verifier::spinoff_prover]
proof fn lemma_over_types(
    l: Lower<'_>,
    left: Val,
    rv: Val,
    e: Expr,
    m: int,
    next: Expr,
    stands: Stands,
)
    requires
        chain_step(e, m, Sign::Over, next),
        gives_chain(l, left, e, m, stands),
        gives_expr(l, rv, next, stands),
        l.aggs is None,
        typed(cols_of(l.env), e),
    ensures
        lowered_sum(left.ty, rv.ty) == meaning::chain_type(cols_of(l.env), e, (m + 1) as nat),
        shaped(cols_of(l.env), rv, next),
        !written_only(next),
        left.ty == meaning::chain_type(cols_of(l.env), e, m as nat),
        meaning::chain_type(cols_of(l.env), e, (m + 1) as nat) == meaning::joined_type(
            meaning::chain_type(cols_of(l.env), e, m as nat),
            meaning::type_of(cols_of(l.env), next),
        ),
{
    let cols = cols_of(l.env);
    let (first, rest) = match e.says {
        Says::Chain(f, rr) => (*f, rr@),
        _ => arbitrary(),
    };
    reveal_with_fuel(everywhere, 2);
    assert(agrees_chain_types(cols, e));
    assert(typed(cols, next));
    assert(agrees_read(e));
    assert(!written_only(next));
    assert(shaped(cols, rv, next));
    let (sign0, next0) = step_at(rest, m);
    assert(sign0 == Sign::Over && next0 == next);
    assert(left.ty == meaning::chain_type(cols, e, m as nat));
    assert(meaning::chain_type(cols, e, (m + 1) as nat) == meaning::joined_type(
        meaning::chain_type(cols, e, m as nat),
        meaning::type_of(cols, next),
    ));
}

/// The same of one step of a chain.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_over_chain(
    l: Lower<'_>,
    left: Val,
    rv: Val,
    r: Val,
    e: Expr,
    m: int,
    next: Expr,
    stands: Stands,
)
    requires
        chain_step(e, m, Sign::Over, next),
        proved(e),
        gives_chain(l, left, e, m, stands),
        gives_expr(l, rv, next, stands),
        r.ty == lowered_sum(left.ty, rv.ty),
        r.one,
        bare_term(r.term),
        quotient_claim(left, rv, r.ty, r),
    ensures
        gives_chain(l, r, e, m + 1, stands),
{
    hide(quotient_claim);
    if l.aggs is None && typed(cols_of(l.env), e) {
        lemma_over_types(l, left, rv, e, m, next, stands);
    }
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_worth(w, r.term, at, meaning::chain_value(q, e, (m + 1) as nat))]
        fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) implies {
        &&& stays_worth(w, r.term, at, meaning::chain_value(q, e, (m + 1) as nat))
        &&& r.one ==> !(meaning::chain_value(q, e, (m + 1) as nat) is List)
    } by {
        lemma_over_question(l, left, rv, r, e, m, next, stands, q, w, at);
    }
}

/// A quotient that the lowering writes is a step of a chain.
pub(super) proof fn lemma_over_steps(
    l: Lower<'_>,
    left: Val,
    rv: Val,
    r: Val,
    first: Expr,
    operator: Sign,
    right: Expr,
    stands: Stands,
)
    requires
        operator is Over,
        proved(right) ==> gives_expr(l, rv, right, stands),
        r.ty == lowered_sum(left.ty, rv.ty),
        r.one,
        bare_term(r.term),
        quotient_claim(left, rv, r.ty, r),
    ensures
        steps(l, left, first, operator, right, r, stands),
{
    assert forall|e: Expr, m: int| #[trigger]
        chain_step(e, m, operator, right) && chain_first(e, first) && proved(e) && gives_chain(
            l,
            left,
            e,
            m,
            stands,
        ) implies gives_chain(l, r, e, m + 1, stands) && bare_term(r.term) by {
        reveal_with_fuel(everywhere, 2);
        assert(proved(right));
        lemma_over_chain(l, left, rv, r, e, m, right, stands);
    }
}

} // verus!
