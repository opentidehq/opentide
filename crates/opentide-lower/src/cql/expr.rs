//! Expressions.
//!
//! What is proved: an expression as a value is worth what `meaning`'s `value` says of it,
//! as a condition it holds exactly where `truth` says so, and the two conditions that `!`
//! is made of are the two ways it may turn, wherever the row is seen. So is the call of a
//! filter inside it, and what its box is told. The functions that give values are stated
//! under `pending_holds` and not proved yet.

use opentide_core::ByteSpan;
use opentide_cql::reading::{Arg, Call, Expr, Given, Kind, Operator, Parameter};
use opentide_mir::spelled::{characters, writes_number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::present;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{
    Operation, arithmetic, divide, modulo, number as as_number, operand,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::read_number as means_number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::lemma_call_worth;
use crate::cast;
use crate::form::{Argument, Constant, Op, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::says_term;
use crate::placed::{self, term};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, lemma_text_worth, says_so, there, true_when, worth};
use crate::words::As;

use super::call::names_a_field;
#[cfg(verus_keep_ghost)]
use super::compared::lemma_written;
use super::compared::number;
#[cfg(verus_keep_ghost)]
use super::elements::lemma_list;
use super::elements::list_call;
use super::expressed::{both_times, signed, twice};
#[cfg(verus_keep_ghost)]
use super::expressed::{either, lemma_reads_a_number, lemma_turned, stands, turned};
#[cfg(verus_keep_ghost)]
use super::held::numeral;
#[cfg(verus_keep_ghost)]
use super::meaning::numbers::{double, no_bool};
#[cfg(verus_keep_ghost)]
use super::meaning::values::{arg_values, call_value, gives_number, vendors_value};
#[cfg(verus_keep_ghost)]
use super::meaning::{
    self, Asked, Ty as Kinds, applied, args_of, argument, boolean, calculates, call_said, chained,
    counted, counts, equal, expr_arg, expression_holds, field, folded, form_args, gives, is_filter,
    is_number, measured, needed_number, negation, of_a_call, ordered, other, parameter_text,
    reads_numbers, room, takes_field, truth, unsaid, unsaid_value, written_number,
};
#[cfg(verus_keep_ghost)]
use super::numbers::made::{lemma_double_is_real, lemma_double_kind};
use super::passing::turned_on;
#[cfg(verus_keep_ghost)]
use super::place::{Told, argument_worth, told_of};
#[cfg(verus_keep_ghost)]
use super::seen::{Place, lemma_field_seen, lemma_seen, one_string};
#[cfg(verus_keep_ghost)]
use super::stages::read::calls::says_call;
#[cfg(verus_keep_ghost)]
use super::steps::calls::passed::is_left;
use super::steps::given;
use super::{Columns, DEPTH, Lowerer};

/// The most operands one expression may chain.
#[verus_verify]
const CHAIN: usize = 16;

/// What an expression gives, as far as the query says.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Ty {
    Str,
    Num,
    Bool,
    Any,
}

verus! {

/// The same word of the meaning.
pub(super) open spec fn known(of: Ty) -> Kinds {
    match of {
        Ty::Str => Kinds::Str,
        Ty::Num => Kinds::Num,
        Ty::Bool => Kinds::Bool,
        Ty::Any => Kinds::Any,
    }
}

/// Whether a value is a number, or nothing.
pub(super) open spec fn counting(v: Value) -> bool {
    numeral(v) || v is Missing
}

/// Whether a term has a value wherever the row is seen: one string, and a number or
/// nothing where it is said to be one.
pub(super) open spec fn has_value(
    of: Place,
    term: Term,
    ty: Ty,
    value: spec_fn(Asked) -> Value,
) -> bool {
    forall|q: Asked, w: World, s: Scope| #[trigger]
        of.sees(q, w, s) ==> worth(w, term, s, value(q)) && one_string(value(q)) && (ty is Num
            ==> counting(value(q)))
}

/// Whether a term is worth what an expression is, and is of the kind that is known of it.
spec fn stood(of: Place, r: (Term, Ty), expr: Expr, depth: nat) -> bool {
    &&& has_value(of, r.0, r.1, |q: Asked| meaning::value(q, expr, depth))
    &&& !of_a_call(expr) ==> forall|q: Asked|
        q.cols == of.cols ==> #[trigger] meaning::kind(q, expr, depth) == known(r.1)
}

/// Whether an expression is one that is not said here.
spec fn unread(expr: Expr) -> bool {
    match expr.is {
        Kind::Name(name) => name@.contains('*'),
        Kind::Paren(of) => !(of.is is Expr),
        Kind::Binary(parts, ops) => !chained(parts@, ops@),
        Kind::Array(_) | Kind::Subquery(_) | Kind::Named(..) | Kind::Deep | Kind::Broken => true,
        _ => false,
    }
}

/// What stands between the parentheses of an expression.
spec fn inside(expr: Expr) -> Option<Expr> {
    match expr.is {
        Kind::Paren(of) => match of.is {
            Given::Expr(x) => Some(x),
            _ => None,
        },
        _ => None,
    }
}

/// What a `!` stands before.
spec fn denies(expr: Expr) -> Option<Expr> {
    match expr.is {
        Kind::Not(of) => Some(*of),
        _ => None,
    }
}

/// What a `-` stands before.
spec fn takes_away(expr: Expr) -> Option<Expr> {
    match expr.is {
        Kind::Minus(of) => Some(*of),
        _ => None,
    }
}

/// The parts and the operators of a chain.
spec fn chain_of(expr: Expr) -> Option<(Seq<Expr>, Seq<Operator>)> {
    match expr.is {
        Kind::Binary(parts, ops) => Some((parts@, ops@)),
        _ => None,
    }
}

/// The call that an expression is.
spec fn call_of(expr: Expr) -> Option<Call> {
    match expr.is {
        Kind::Call(call) => Some(call),
        _ => None,
    }
}

/// Whether two conditions say which way `!` turns a value.
pub(super) open spec fn both_ways(
    of: Place,
    are: (Predicate, Predicate),
    value: spec_fn(Asked) -> Value,
) -> bool {
    forall|q: Asked, w: World, s: Scope| #[trigger]
        of.sees(q, w, s) ==> true_when(w, are.0, s, turned(value(q)).0) && true_when(
            w,
            are.1,
            s,
            turned(value(q)).1,
        )
}

/// Whether two conditions are those of a value that is `true`, `false` or nothing.
spec fn decides(of: Place, are: (Predicate, Predicate), value: spec_fn(Asked) -> Value) -> bool {
    forall|q: Asked, w: World, s: Scope| #[trigger]
        of.sees(q, w, s) ==> (value(q) is Bool || value(q) is Missing) && true_when(
            w,
            are.0,
            s,
            value(q) == Value::Bool(true),
        ) && true_when(w, are.1, s, value(q) == Value::Bool(false))
}

/// What is not said is a box, and nothing is known of it.
proof fn lemma_unread(q: Asked, expr: Expr, depth: nat)
    requires
        depth >= DEPTH || unread(expr),
    ensures
        meaning::value(q, expr, depth) == unsaid_value(q, "expression"@, expr.at),
        meaning::kind(q, expr, depth) is Any,
{
}

/// Parentheses change nothing but the depth.
proof fn lemma_inside(q: Asked, expr: Expr, depth: nat)
    requires
        depth < DEPTH,
        inside(expr) is Some,
    ensures
        ({
            let x = inside(expr)->0;
            &&& meaning::value(q, expr, depth) == meaning::value(q, x, depth + 1)
            &&& meaning::kind(q, expr, depth) == meaning::kind(q, x, depth + 1)
            &&& truth(q, expr, depth) == truth(q, x, depth + 1)
            &&& of_a_call(expr) == of_a_call(x)
        }),
{
}

/// `!` turns the value that stands two deeper.
proof fn lemma_not(q: Asked, expr: Expr, depth: nat)
    requires
        depth < DEPTH,
        denies(expr) is Some,
    ensures
        ({
            let x = denies(expr)->0;
            &&& meaning::value(q, expr, depth) == negation(meaning::value(q, x, depth + 2))
            &&& meaning::kind(q, expr, depth) is Bool
            &&& truth(q, expr, depth) == if meaning::kind(q, x, depth + 2) is Bool {
                !truth(q, x, depth + 2)
            } else {
                boolean(meaning::value(q, expr, depth)) == Some(true)
            }
        }),
{
}

/// The value of a chain that is said, and what is known of it.
proof fn lemma_chain(q: Asked, expr: Expr, depth: nat)
    requires
        depth < DEPTH,
        chain_of(expr) matches Some(of) && chained(of.0, of.1),
    ensures
        ({
            let (parts, ops) = chain_of(expr)->0;
            &&& meaning::value(q, expr, depth) == folded(q, parts, ops, ops.len(), depth)
            &&& calculates(ops[0]) ==> meaning::kind(q, expr, depth) is Num
            &&& !calculates(ops[0]) ==> ops.len() == 1 && meaning::kind(q, expr, depth) is Bool
        }),
{
    let (_, ops) = chain_of(expr)->0;
    assert(ops.last() == ops[ops.len() - 1]);
    if !calculates(ops[0]) {
        assert(ops.len() == 1);
    }
}

/// The value of a call of a filter is whether it holds.
proof fn lemma_filtered(q: Asked, expr: Expr, depth: nat)
    requires
        depth < DEPTH,
        call_of(expr) matches Some(call) && is_filter(call.name@),
    ensures
        ({
            let call = call_of(expr)->0;
            meaning::value(q, expr, depth) == Value::Bool(expression_holds(q, call, depth))
        }),
{
}

/// What is known of a field.
proof fn lemma_name_kind(q: Asked, expr: Expr, depth: nat)
    requires
        depth < DEPTH,
    ensures
        expr.is matches Kind::Name(name) ==> meaning::kind(q, expr, depth) == if !name@.contains(
            '*',
        ) && is_number(q, name@) {
            Kinds::Num
        } else {
            Kinds::Any
        },
{
}

/// What is known of a call.
proof fn lemma_call_kind(q: Asked, expr: Expr, depth: nat)
    requires
        depth < DEPTH,
        call_of(expr) is Some,
    ensures
        ({
            let name = call_of(expr)->0.name@;
            meaning::kind(q, expr, depth) == if is_filter(name) {
                Kinds::Bool
            } else if gives_number(name) {
                Kinds::Num
            } else {
                Kinds::Any
            }
        }),
{
}

/// What holds as a condition, of what is no `!` and stands in no parentheses.
proof fn lemma_truth(q: Asked, expr: Expr, depth: nat)
    requires
        depth < DEPTH,
        denies(expr) is None,
        inside(expr) is None,
    ensures
        truth(q, expr, depth) == (boolean(meaning::value(q, expr, depth)) == Some(true)),
{
}

/// Of what is `true`, `false` or nothing, `!` turns what it is.
proof fn lemma_as_decided(v: Value)
    requires
        v is Bool || v is Missing,
    ensures
        turned(v) == (v == Value::Bool(true), v == Value::Bool(false)),
{
    lemma_turned(v == Value::Bool(true), v == Value::Bool(false));
    assert(v == either(v == Value::Bool(true), v == Value::Bool(false)));
}

/// It is taken as a condition where it is `true`.
proof fn lemma_decided_truth(v: Value)
    requires
        v is Bool || v is Missing,
    ensures
        (boolean(v) == Some(true)) == (v == Value::Bool(true)),
{
    lemma_turned(v == Value::Bool(true), v == Value::Bool(false));
    assert(v == either(v == Value::Bool(true), v == Value::Bool(false)));
}

/// `!` of a `!` is the other of the two ways.
proof fn lemma_turned_back(v: Value)
    ensures
        turned(negation(v)) == (turned(v).1, turned(v).0),
{
    lemma_turned(turned(v).1, turned(v).0);
    assert(negation(v) == either(turned(v).1, turned(v).0));
}

/// What is calculated of numbers is a number, or nothing.
proof fn lemma_calculated(op: Operator, q: Asked, a: Value, b: Value, ka: Kinds, kb: Kinds)
    requires
        calculates(op),
        counting(a),
        counting(b),
    ensures
        counting(applied(q, op, a, ka, b, kb)),
{
}

/// What the parts up to `n` are worth, from the left.
spec fn so_far(q: Asked, parts: Seq<Expr>, ops: Seq<Operator>, n: nat, depth: nat) -> Value {
    if n == 0 {
        measured(q, parts[0], depth + 1)
    } else {
        folded(q, parts, ops, n, depth)
    }
}

/// One part more.
proof fn lemma_one_more(q: Asked, parts: Seq<Expr>, ops: Seq<Operator>, n: nat, depth: nat)
    requires
        depth < DEPTH,
        n < ops.len(),
        parts.len() == ops.len() + 1,
        forall|i: int| 0 <= i < ops.len() ==> calculates(#[trigger] ops[i]),
    ensures
        exists|ka: Kinds, kb: Kinds|
            so_far(q, parts, ops, n + 1, depth) == #[trigger] applied(
                q,
                ops[n as int],
                so_far(q, parts, ops, n, depth),
                ka,
                measured(q, parts[n as int + 1], depth + 1),
                kb,
            ),
{
    reveal_with_fuel(folded, 1);
    assert(calculates(ops[n as int]));
    let ka = if n > 0 {
        gives(ops[n - 1])
    } else {
        meaning::kind(q, parts[0], depth + 1)
    };
    let kb = meaning::kind(q, parts[n as int + 1], depth + 1);
    assert(so_far(q, parts, ops, n + 1, depth) == applied(
        q,
        ops[n as int],
        so_far(q, parts, ops, n, depth),
        ka,
        measured(q, parts[n as int + 1], depth + 1),
        kb,
    ));
}

/// Whether a term has the value of the parts up to `n`.
#[verifier::opaque]
spec fn worth_so_far(
    of: Place,
    term: Term,
    parts: Seq<Expr>,
    ops: Seq<Operator>,
    n: nat,
    depth: nat,
) -> bool {
    has_value(of, term, Ty::Num, |q: Asked| so_far(q, parts, ops, n, depth))
}

/// The first part is what is so far before any other.
proof fn lemma_first_part(of: Place, term: Term, parts: Seq<Expr>, ops: Seq<Operator>, depth: nat)
    requires
        has_value(of, term, Ty::Num, |q: Asked| measured(q, parts[0], depth + 1)),
    ensures
        worth_so_far(of, term, parts, ops, 0, depth),
{
    reveal(worth_so_far);
    assert forall|q: Asked, w: World, s: Scope| #[trigger] of.sees(q, w, s) implies ({
        let v = so_far(q, parts, ops, 0, depth);
        worth(w, term, s, v) && one_string(v) && counting(v)
    }) by {}
}

/// What is so far after the last part is the whole.
proof fn lemma_every_part(of: Place, term: Term, parts: Seq<Expr>, ops: Seq<Operator>, depth: nat)
    requires
        ops.len() > 0,
        worth_so_far(of, term, parts, ops, ops.len(), depth),
    ensures
        has_value(of, term, Ty::Num, |q: Asked| folded(q, parts, ops, ops.len(), depth)),
{
    reveal(worth_so_far);
    assert forall|q: Asked, w: World, s: Scope| #[trigger] of.sees(q, w, s) implies ({
        let v = folded(q, parts, ops, ops.len(), depth);
        worth(w, term, s, v) && one_string(v) && counting(v)
    }) by {
        assert(so_far(q, parts, ops, ops.len(), depth) == folded(q, parts, ops, ops.len(), depth));
    }
}

/// The calculation of what is so far and one part more has the value so far of both.
proof fn lemma_so_far(
    of: Place,
    parts: Seq<Expr>,
    ops: Seq<Operator>,
    n: nat,
    depth: nat,
    a: Term,
    b: Term,
    r: Term,
)
    requires
        depth < DEPTH,
        n < ops.len(),
        parts.len() == ops.len() + 1,
        forall|j: int| 0 <= j < ops.len() ==> calculates(#[trigger] ops[j]),
        worth_so_far(of, a, parts, ops, n, depth),
        has_value(of, b, Ty::Num, |q: Asked| measured(q, parts[n as int + 1], depth + 1)),
        forall|q: Asked, w: World, s: Scope, u: Value, v: Value, ku: Kinds, kv: Kinds|
            #![trigger worth(w, a, s, u), worth(w, b, s, v), applied(q, ops[n as int], u, ku, v, kv)]
            q.env == w.env && worth(w, a, s, u) && worth(w, b, s, v) && one_string(u) && one_string(
                v,
            ) ==> worth(w, r, s, applied(q, ops[n as int], u, ku, v, kv)),
    ensures
        worth_so_far(of, r, parts, ops, n + 1, depth),
{
    reveal(worth_so_far);
    assert forall|q: Asked, w: World, s: Scope| #[trigger] of.sees(q, w, s) implies ({
        let v = so_far(q, parts, ops, n + 1, depth);
        worth(w, r, s, v) && one_string(v) && counting(v)
    }) by {
        lemma_seen(of, q, w, s);
        let (u, v) = (so_far(q, parts, ops, n, depth), measured(q, parts[n as int + 1], depth + 1));
        assert(worth(w, a, s, u) && counting(u));
        assert(worth(w, b, s, v) && counting(v));
        lemma_one_more(q, parts, ops, n, depth);
        let (ka, kb) = choose|ka: Kinds, kb: Kinds|
            so_far(q, parts, ops, n + 1, depth) == #[trigger] applied(
                q,
                ops[n as int],
                u,
                ka,
                v,
                kb,
            );
        lemma_calculated(ops[n as int], q, u, v, ka, kb);
    }
}

/// The double of a text that writes a number is that of the number.
pub(super) proof fn lemma_double_of(p: Seq<char>)
    ensures
        double(written_number(p)) == double(Value::Str(p)),
{
    lemma_reads_a_number(Value::Str(p));
}

/// What is left of a value without the booleans is read as the same number.
pub(super) proof fn lemma_no_bool(v: Value)
    ensures
        counted(no_bool(v)) == counted(v),
        double(no_bool(v)) == double(v),
        one_string(v) ==> one_string(no_bool(v)),
{
    reveal(counted);
}

/// Two values that are the same are there.
proof fn lemma_same_are_there(q: Asked, a: Value, ka: Kinds, b: Value, kb: Kinds)
    requires
        equal(q, a, ka, b, kb),
    ensures
        there(a) && there(b),
{
    reveal(counted);
}

/// What `==` and `!=` say, by whether both sides are there and are the same.
proof fn lemma_likeness(
    q: Asked,
    parts: Seq<Expr>,
    ops: Seq<Operator>,
    depth: nat,
    ka: Kinds,
    kb: Kinds,
)
    requires
        depth < DEPTH,
        parts.len() == 2,
        ops.len() == 1,
        ops[0] is Eq || ops[0] is Ne,
        meaning::kind(q, parts[0], depth + 1) == ka,
        meaning::kind(q, parts[1], depth + 1) == kb,
    ensures
        ({
            let u = meaning::value(q, parts[0], depth + 1);
            let v = meaning::value(q, parts[1], depth + 1);
            let same = equal(q, u, ka, v, kb);
            let other = there(u) && there(v) && !same;
            let said = folded(q, parts, ops, 1, depth);
            &&& said is Bool || said is Missing
            &&& (said == Value::Bool(true)) == (if ops[0] is Eq {
                same
            } else {
                other
            })
            &&& (said == Value::Bool(false)) == (if ops[0] is Eq {
                other
            } else {
                same
            })
        }),
{
    hide(equal);
    reveal_with_fuel(folded, 1);
    let u = meaning::value(q, parts[0], depth + 1);
    let v = meaning::value(q, parts[1], depth + 1);
    let op = ops[0];
    assert(!calculates(op) && !reads_numbers(op));
    assert(folded(q, parts, ops, 1, depth) == applied(q, op, u, ka, v, kb));
    if equal(q, u, ka, v, kb) {
        lemma_same_are_there(q, u, ka, v, kb);
    }
}

/// An order and its opposite are the two answers of a comparison.
proof fn lemma_opposite(q: Asked, op: Operator, a: Value, ka: Kinds, b: Value, kb: Kinds)
    requires
        op is Lt || op is Le || op is Gt || op is Ge,
        !(a is Bool),
        !(b is Bool),
    ensures
        ({
            let v = applied(q, op, a, ka, b, kb);
            let (yes, no) = orders(op);
            &&& v is Bool || v is Missing
            &&& stands(yes, As::Number, a, b) == (v == Value::Bool(true))
            &&& stands(no, As::Number, a, b) == (v == Value::Bool(false))
        }),
{
}

/// An order reads of its sides their numbers alone.
proof fn lemma_order_counts(
    q: Asked,
    op: Operator,
    u: Value,
    v: Value,
    m: Value,
    n: Value,
    ka: Kinds,
    kb: Kinds,
)
    requires
        op is Lt || op is Le || op is Gt || op is Ge,
        counted(u) == counted(m),
        counted(v) == counted(n),
    ensures
        applied(q, op, u, ka, v, kb) == applied(q, op, m, ka, n, kb),
{
}

/// The order of an operator, and its opposite.
spec fn orders(op: Operator) -> (Op, Op) {
    match op {
        Operator::Lt => (Op::Lt, Op::Ge),
        Operator::Le => (Op::Le, Op::Gt),
        Operator::Gt => (Op::Gt, Op::Le),
        _ => (Op::Ge, Op::Lt),
    }
}

} // verus!

/// Whether an operator calculates.
#[verus_spec(r => ensures r == calculates(op))]
fn adds_up(op: Operator) -> bool {
    matches!(
        op,
        Operator::Add
            | Operator::Subtract
            | Operator::Multiply
            | Operator::Divide
            | Operator::Modulo
    )
}

/// Whether a number that is written is read as one: `1e999` is beyond every double, and so
/// a text.
#[verus_spec(r => ensures r == (means_number(raw@) is Some))]
fn is_read(raw: &str) -> bool {
    opentide_mir::read_number(raw).is_some()
}

/// Whether a chain of operators is one that is read here.
#[verus_spec(r => ensures r == chained(parts@, ops@))]
fn is_chain(parts: &[Expr], ops: &[Operator]) -> bool {
    if ops.is_empty() || ops.len() >= CHAIN || parts.len() != ops.len() + 1 {
        return false;
    }
    if ops.len() == 1 && !matches!(ops[0], Operator::Link) {
        return true;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= ops@.len(),
            ops@.len() == 1 ==> ops@[0] is Link,
            forall|j: int| 0 <= j < i ==> calculates(#[trigger] ops@[j]),
        decreases ops@.len() - i,
    ))]
    while i < ops.len() {
        if !adds_up(ops[i]) {
            proof! { assert(!calculates(ops@[i as int])); }
            return false;
        }
        i += 1;
    }
    true
}

/// Whether an expression is a call, also between parentheses.
#[verus_spec(r =>
    ensures
        r == of_a_call(*expr),
    decreases expr,
)]
fn is_a_call(expr: &Expr) -> bool {
    match &expr.is {
        Kind::Call(_) => true,
        Kind::Paren(of) => match &of.is {
            Given::Expr(x) => is_a_call(x),
            _ => false,
        },
        _ => false,
    }
}

/// Whether a function is one of the filters.
#[verus_spec(r => ensures r == is_filter(name@))]
pub(super) fn filters(name: &str) -> bool {
    name == "test"
        || name == "in"
        || name == "wildcard"
        || name == "cidr"
        || name == "text:contains"
        || name == "text:startsWith"
        || name == "text:endsWith"
        || name == "regex"
        || name == "array:contains"
        || name == "array:regex"
        || name == "array:exists"
}

/// Whether a text starts with `math:` and goes on.
#[verus_spec(r => ensures r == (name@.len() > 5 && name@.take(5) == "math:"@))]
fn of_math(name: &str) -> bool {
    let letters = characters(name);
    proof! { reveal_strlit("math:"); }
    let r = letters.len() > 5
        && letters[0] == 'm'
        && letters[1] == 'a'
        && letters[2] == 't'
        && letters[3] == 'h'
        && letters[4] == ':';
    proof! {
        if r {
            assert(name@.take(5) =~= "math:"@);
        } else if name@.len() > 5 && name@.take(5) == "math:"@ {
            let of = name@.take(5);
            assert(of[0] == 'm' && of[1] == 'a' && of[2] == 't' && of[3] == 'h' && of[4] == ':');
        }
    }
    r
}

/// Whether a function gives a number.
#[verus_spec(r => ensures r == gives_number(name@))]
fn numbers(name: &str) -> bool {
    of_math(name)
        || name == "time:year"
        || name == "time:month"
        || name == "time:dayOfMonth"
        || name == "time:hour"
        || name == "time:minute"
        || name == "time:second"
        || name == "time:millisecond"
        || name == "time:dayOfWeek"
        || name == "time:dayOfYear"
        || name == "time:weekOfYear"
        || name == "length"
        || name == "text:length"
        || name == "text:positionOf"
        || name == "text:editDistance"
        || name == "hash"
        || name == "parseInt"
        || name == "round"
        || name == "parseTimestamp"
        || name == "duration"
        || name == "array:length"
        || name == "shannonEntropy"
        || name == "geography:distance"
        || name == "now"
        || name == "start"
        || name == "end"
}

#[verus_verify]
impl Lowerer<'_> {
    /// What is known of an expression that stands so deep, before there is a row.
    #[verus_spec(r =>
        ensures
            forall|q: Asked| q.cols == cols.layout() ==> #[trigger] meaning::kind(q, *expr, depth as nat) == known(r),
        decreases room(depth as nat),
    )]
    fn kind(&self, expr: &Expr, depth: usize, cols: &Columns) -> Ty {
        if depth >= DEPTH {
            return Ty::Any;
        }
        match &expr.is {
            Kind::Text(_) => Ty::Str,
            Kind::Number(raw) | Kind::Signed(raw) => {
                if is_read(raw.as_str()) {
                    Ty::Num
                } else {
                    Ty::Any
                }
            }
            Kind::Minus(_) => Ty::Num,
            Kind::Bool(..) | Kind::Not(_) => Ty::Bool,
            Kind::Name(name) => {
                let numeric = !starred(name.as_str()) && self.read(name, cols, expr.at).1;
                proof! {
                    assert forall|q: Asked| q.cols == cols.layout() implies
                        #[trigger] meaning::kind(q, *expr, depth as nat) == (if numeric { Kinds::Num } else { Kinds::Any }) by {
                        lemma_name_kind(q, *expr, depth as nat);
                        assert(is_number(q, name@) == is_number(q, name@));
                    }
                }
                if numeric { Ty::Num } else { Ty::Any }
            }
            Kind::Paren(of) => match &of.is {
                Given::Expr(x) => {
                    let r = self.kind(x, depth + 1, cols);
                    proof! {
                        assert forall|q: Asked| q.cols == cols.layout() implies
                            #[trigger] meaning::kind(q, *expr, depth as nat) == known(r) by {
                            lemma_inside(q, *expr, depth as nat);
                            assert(meaning::kind(q, *x, (depth + 1) as nat) == known(r));
                        }
                    }
                    r
                }
                _ => Ty::Any,
            },
            Kind::Binary(parts, ops) => {
                if is_chain(parts.as_slice(), ops.as_slice()) {
                    proof! {
                        assert forall|q: Asked| q.cols == cols.layout() implies
                            #[trigger] meaning::kind(q, *expr, depth as nat) == (if calculates(ops@[0]) { Kinds::Num } else { Kinds::Bool }) by {
                            lemma_chain(q, *expr, depth as nat);
                        }
                    }
                    if adds_up(ops[0]) { Ty::Num } else { Ty::Bool }
                } else {
                    Ty::Any
                }
            }
            Kind::Call(call) => {
                let r = if filters(call.name.as_str()) {
                    Ty::Bool
                } else if numbers(call.name.as_str()) {
                    Ty::Num
                } else {
                    Ty::Any
                };
                proof! {
                    assert forall|q: Asked| true implies #[trigger] meaning::kind(q, *expr, depth as nat) == known(r) by {
                        lemma_call_kind(q, *expr, depth as nat);
                    }
                }
                r
            }
            _ => Ty::Any,
        }
    }

    /// The box of an expression that is not said here.
    #[verus_spec(r =>
        ensures
            has_value(self.place(*cols), r.0, r.1, |q: Asked| unsaid_value(q, "expression"@, at)),
            r.1 is Any,
    )]
    fn unsaid(&self, at: ByteSpan, cols: &Columns) -> (Term, Ty) {
        let r = self.boxed_term(at, "expression", Why::Unsupported, cols);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                implies one_string(unsaid_value(q, "expression"@, at)) by {
                super::seen::lemma_answer_one_string(self.place(*cols), q, w, s, "expression"@, meaning::form_args(q, at));
            }
        }
        (r, Ty::Any)
    }

    /// A value the query writes, at its place.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value| worth(w, of, s, v) ==> #[trigger] worth(w, r, s, v),
    )]
    fn stated(&self, of: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost given = of; }
        let r = term(&self.s, of, at);
        proof! {
            assert forall|w: World, s: Scope, v: Value| worth(w, given, s, v) implies #[trigger] worth(w, r, s, v) by {
                super::numbers::made::lemma_placed_worth(w, r, given, s, v);
            }
        }
        r
    }

    /// The text that stands for a parameter: its default, or `*`.
    #[verus_spec(r =>
        ensures
            has_value(self.place(*cols), r, Ty::Any, |q: Asked| Value::Str(parameter_text(q, *of))),
    )]
    pub(super) fn parameter(&self, of: &Parameter, cols: &Columns, at: ByteSpan) -> Term {
        let star = self.a_text("*", at);
        match &of.default {
            Some(default) => {
                let text = self.a_text(default.as_str(), at);
                proof_decl! { let ghost (first, second) = (text, star); }
                let r = self.either_term("parameter_default", text, star, cols, at);
                proof! {
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                        implies worth(w, r, s, Value::Str(parameter_text(q, *of))) by {
                        assert(worth(w, first, s, Value::Str(default@)));
                        assert(worth(w, second, s, Value::Str("*"@)));
                    }
                }
                r
            }
            None => star,
        }
    }

    /// A text the query writes.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Str(of@)),
    )]
    fn a_text(&self, of: &str, at: ByteSpan) -> Term {
        let text = Term::text(of);
        proof! {
            assert forall|w: World, s: Scope| #[trigger] worth(w, text, s, Value::Str(of@)) by {
                lemma_text_worth(w, text, s, of@);
            }
        }
        self.stated(text, at)
    }

    /// A number the query writes, and whether it is one.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope| #[trigger] worth(w, r.0, s, written_number(raw@)),
            one_string(written_number(raw@)),
            r.1 == (if means_number(raw@) is Some { Ty::Num } else { Ty::Any }),
            r.1 is Num ==> counting(written_number(raw@)),
    )]
    pub(super) fn a_number(&self, raw: &str, at: ByteSpan) -> (Term, Ty) {
        let made = number(raw);
        proof! {
            lemma_written(raw@);
            lemma_reads_a_number(Value::Str(raw@));
        }
        let ty = if is_read(raw) { Ty::Num } else { Ty::Any };
        (self.stated(made, at), ty)
    }

    /// `true` or `false`.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Bool(is)),
    )]
    fn a_truth(&self, is: bool, at: ByteSpan) -> Term {
        let made = Term::constant(Constant::Bool(is));
        proof! {
            assert forall|w: World, s: Scope| #[trigger] worth(w, made, s, Value::Bool(is)) by {
                lemma_constant_worth(w, Constant::Bool(is), made, s);
            }
        }
        self.stated(made, at)
    }

    /// A field, and whether it is known to hold a number.
    #[verus_spec(r =>
        ensures
            has_value(self.place(*cols), r.0, r.1, |q: Asked| field(q, name@)),
            forall|q: Asked| q.cols == cols.layout() ==> #[trigger] is_number(q, name@) == (r.1 is Num),
            r.1 is Num || r.1 is Any,
    )]
    fn a_field(&self, name: &str, cols: &Columns, at: ByteSpan) -> (Term, Ty) {
        let (read, numeric) = self.read(name, cols, at);
        proof! {
            let place = self.place(*cols);
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s)
                implies one_string(field(q, name@)) && (numeric ==> counting(field(q, name@))) by {
                lemma_field_seen(place, q, w, s, name@);
                assert(is_number(q, name@) == numeric);
            }
        }
        (read, if numeric { Ty::Num } else { Ty::Any })
    }

    /// The box of an expression that is not said here, or stands too deep.
    #[verus_spec(r =>
        requires
            self.depth >= DEPTH || unread(*expr),
        ensures
            stood(self.place(*cols), r, *expr, self.depth as nat),
    )]
    fn not_said(&self, expr: &Expr, cols: &Columns) -> (Term, Ty) {
        let r = self.unsaid(expr.at, cols);
        proof! {
            assert forall|q: Asked| true implies
                #[trigger] meaning::kind(q, *expr, self.depth as nat) is Any
                    && meaning::value(q, *expr, self.depth as nat) == unsaid_value(q, "expression"@, expr.at) by {
                lemma_unread(q, *expr, self.depth as nat);
            }
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) implies
                worth(w, r.0, s, meaning::value(q, *expr, self.depth as nat))
                    && one_string(meaning::value(q, *expr, self.depth as nat)) by {
                lemma_unread(q, *expr, self.depth as nat);
            }
        }
        r
    }

    /// What the query writes out, a field or a parameter.
    #[verus_spec(r =>
        requires
            self.depth < DEPTH,
            expr.is is Text || expr.is is Number || expr.is is Signed || expr.is is Bool
                || expr.is is Name || expr.is is Parameter,
        ensures
            stood(self.place(*cols), r, *expr, self.depth as nat),
    )]
    fn leaf(&self, expr: &Expr, cols: &Columns) -> (Term, Ty) {
        let at = expr.at;
        match &expr.is {
            Kind::Text(of) => (self.a_text(of.as_str(), at), Ty::Str),
            Kind::Number(of) | Kind::Signed(of) => self.a_number(of.as_str(), at),
            Kind::Bool(is, _) => (self.a_truth(*is, at), Ty::Bool),
            Kind::Parameter(of) => (self.parameter(of, cols, at), Ty::Any),
            // A pattern in the place of a field names no one field.
            Kind::Name(name) => {
                if starred(name.as_str()) {
                    self.not_said(expr, cols)
                } else {
                    self.a_field(name.as_str(), cols, at)
                }
            }
            _ => self.not_said(expr, cols),
        }
    }

    /// An expression as a value.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
        ensures
            final(self).as_before(*old(self)),
            has_value(old(self).place(*cols), r.0, r.1, |q: Asked| meaning::value(q, *expr, old(self).depth as nat)),
            !of_a_call(*expr) ==> forall|q: Asked| q.cols == cols.layout() ==>
                #[trigger] meaning::kind(q, *expr, old(self).depth as nat) == known(r.1),
        decreases room(old(self).depth as nat), 9nat,
    )]
    pub(super) fn value(&mut self, expr: &Expr, cols: &Columns) -> (Term, Ty) {
        proof_decl! {
            let ghost depth = old(self).depth as nat;
            let ghost place = old(self).place(*cols);
        }
        if self.depth >= DEPTH {
            return self.not_said(expr, cols);
        }
        match &expr.is {
            Kind::Text(_)
            | Kind::Number(_)
            | Kind::Signed(_)
            | Kind::Bool(..)
            | Kind::Name(_)
            | Kind::Parameter(_) => self.leaf(expr, cols),
            Kind::Paren(of) => match &of.is {
                Given::Expr(x) => {
                    self.depth += 1;
                    let inner = self.value(x, cols);
                    self.depth -= 1;
                    proof! {
                        assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies
                            meaning::value(q, *expr, depth) == meaning::value(q, *x, depth + 1) by {
                            lemma_inside(q, *expr, depth);
                        }
                        assert forall|q: Asked| q.cols == place.cols && !of_a_call(*expr) implies
                            #[trigger] meaning::kind(q, *expr, depth) == known(inner.1) by {
                            lemma_inside(q, *expr, depth);
                        }
                        assert(stood(place, inner, *expr, depth));
                    }
                    inner
                }
                _ => self.not_said(expr, cols),
            },
            Kind::Minus(of) => self.less(expr, of, cols),
            Kind::Not(_) => self.whether(expr, cols),
            Kind::Binary(parts, ops) => {
                if is_chain(parts.as_slice(), ops.as_slice()) {
                    self.chain(expr, parts.as_slice(), ops.as_slice(), cols)
                } else {
                    self.not_said(expr, cols)
                }
            }
            Kind::Call(call) => self.called(expr, call, cols),
            Kind::Array(_) | Kind::Subquery(_) | Kind::Named(..) | Kind::Deep | Kind::Broken => {
                self.not_said(expr, cols)
            }
        }
    }

    /// `-a` as a value.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
            takes_away(*expr) == Some(*of),
        ensures
            final(self).as_before(*old(self)),
            stood(old(self).place(*cols), r, *expr, old(self).depth as nat),
        decreases room(old(self).depth as nat), 8nat,
    )]
    fn less(&mut self, expr: &Expr, of: &Expr, cols: &Columns) -> (Term, Ty) {
        (self.minus(of, cols, expr.at), Ty::Num)
    }

    /// `!a` as a value.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
            denies(*expr) is Some,
        ensures
            final(self).as_before(*old(self)),
            stood(old(self).place(*cols), r, *expr, old(self).depth as nat),
        decreases room(old(self).depth as nat), 8nat,
    )]
    fn whether(&mut self, expr: &Expr, cols: &Columns) -> (Term, Ty) {
        proof_decl! {
            let ghost depth = old(self).depth as nat;
            let ghost place = old(self).place(*cols);
        }
        let (yes, no) = self.answers(expr, cols);
        proof_decl! { let ghost asked = (yes, no); }
        let r = self.decided(yes, no, expr.at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies ({
                let v = meaning::value(q, *expr, depth);
                worth(w, r, s, v) && one_string(v)
            }) by {
                let v = meaning::value(q, *expr, depth);
                lemma_negated_is_decided(q, *expr, depth);
                assert(true_when(w, asked.0, s, turned(v).0));
                assert(true_when(w, asked.1, s, turned(v).1));
                assert(either(turned(v).0, turned(v).1) == v);
            }
            assert forall|q: Asked| true implies #[trigger] meaning::kind(q, *expr, depth) is Bool by {
                lemma_not(q, *expr, depth);
            }
        }
        (r, Ty::Bool)
    }

    /// A chain of operators as a value.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
            chain_of(*expr) == Some((parts@, ops@)),
            chained(parts@, ops@),
        ensures
            final(self).as_before(*old(self)),
            stood(old(self).place(*cols), r, *expr, old(self).depth as nat),
        decreases room(old(self).depth as nat), 8nat,
    )]
    fn chain(
        &mut self,
        expr: &Expr,
        parts: &[Expr],
        ops: &[Operator],
        cols: &Columns,
    ) -> (Term, Ty) {
        proof_decl! {
            let ghost depth = old(self).depth as nat;
            let ghost place = old(self).place(*cols);
        }
        proof! {
            assert forall|q: Asked| true implies #[trigger] meaning::kind(q, *expr, depth) == (if calculates(ops@[0]) { Kinds::Num } else { Kinds::Bool })
                && meaning::value(q, *expr, depth) == folded(q, parts@, ops@, ops@.len(), depth) by {
                lemma_chain(q, *expr, depth);
            }
        }
        if adds_up(ops[0]) {
            let r = self.calculation_of(parts, ops, cols, expr.at);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies
                    meaning::value(q, *expr, depth) == folded(q, parts@, ops@, ops@.len(), depth) by {
                    lemma_chain(q, *expr, depth);
                }
            }
            return (r, Ty::Num);
        }
        let (yes, no) = self.comparison(parts, ops, cols, expr.at);
        proof_decl! { let ghost asked = (yes, no); }
        let r = self.decided(yes, no, expr.at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies ({
                let v = meaning::value(q, *expr, depth);
                worth(w, r, s, v) && one_string(v)
            }) by {
                lemma_chain(q, *expr, depth);
                let v = folded(q, parts@, ops@, 1, depth);
                assert(true_when(w, asked.0, s, v == Value::Bool(true)));
                assert(true_when(w, asked.1, s, v == Value::Bool(false)));
                assert(either(v == Value::Bool(true), v == Value::Bool(false)) == v);
            }
        }
        (r, Ty::Bool)
    }

    /// A call as a value.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
            call_of(*expr) == Some(*call),
        ensures
            final(self).as_before(*old(self)),
            stood(old(self).place(*cols), r, *expr, old(self).depth as nat),
        decreases room(old(self).depth as nat), 8nat,
    )]
    fn called(&mut self, expr: &Expr, call: &Call, cols: &Columns) -> (Term, Ty) {
        if !filters(call.name.as_str()) {
            return self.call_worth(call, cols);
        }
        proof_decl! {
            let ghost depth = old(self).depth as nat;
            let ghost place = old(self).place(*cols);
        }
        let (yes, no) = self.passed_or_not(expr, call, cols);
        proof_decl! { let ghost asked = (yes, no); }
        let r = self.decided(yes, no, expr.at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies ({
                let v = meaning::value(q, *expr, depth);
                worth(w, r, s, v) && one_string(v)
            }) by {
                let v = meaning::value(q, *expr, depth);
                lemma_filtered(q, *expr, depth);
                assert(true_when(w, asked.0, s, v == Value::Bool(true)));
                assert(true_when(w, asked.1, s, v == Value::Bool(false)));
                assert(either(v == Value::Bool(true), v == Value::Bool(false)) == v);
            }
        }
        (r, Ty::Bool)
    }

    /// The two answers of a call of a filter.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
            call_of(*expr) == Some(*call),
            is_filter(call.name@),
        ensures
            final(self).as_before(*old(self)),
            decides(old(self).place(*cols), r, |q: Asked| meaning::value(q, *expr, old(self).depth as nat)),
            forall|q: Asked| #[trigger] meaning::value(q, *expr, old(self).depth as nat) is Bool,
        decreases room(old(self).depth as nat), 5nat,
    )]
    fn passed_or_not(
        &mut self,
        expr: &Expr,
        call: &Call,
        cols: &Columns,
    ) -> (Predicate, Predicate) {
        proof_decl! {
            let ghost depth = old(self).depth as nat;
            let ghost place = old(self).place(*cols);
        }
        let test = self.call_holds(call, cols);
        let not = placed::not(&self.s, both_times(&test), expr.at);
        proof! {
            assert forall|q: Asked| true implies #[trigger] meaning::value(q, *expr, depth) is Bool by {
                lemma_filtered(q, *expr, depth);
            }
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies ({
                let v = meaning::value(q, *expr, depth);
                true_when(w, test, s, v == Value::Bool(true)) && true_when(w, not, s, v == Value::Bool(false))
            }) by {
                lemma_filtered(q, *expr, depth);
                let holds = expression_holds(q, *call, depth);
                assert(true_when(w, test, s, holds));
                assert(true_when(w, not, s, !holds));
            }
        }
        (test, not)
    }

    /// `-a`: nothing less the value.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
        ensures
            final(self).as_before(*old(self)),
            has_value(old(self).place(*cols), r, Ty::Num, |q: Asked|
                arithmetic(Operation::Subtract, Value::Int(0), measured(q, *of, (old(self).depth + 1) as nat))),
        decreases room(old(self).depth as nat), 7nat,
    )]
    fn minus(&mut self, of: &Expr, cols: &Columns, at: ByteSpan) -> Term {
        proof_decl! {
            let ghost place = old(self).place(*cols);
            let ghost below = (old(self).depth + 1) as nat;
        }
        self.depth += 1;
        let value = self.measure(of, cols);
        self.depth -= 1;
        let zero = self.whole(0, at);
        proof_decl! { let ghost (a, b) = (zero, value); }
        let r = self.calculation(Operator::Subtract, zero, value, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies ({
                let v = arithmetic(Operation::Subtract, Value::Int(0), measured(q, *of, below));
                worth(w, r, s, v) && one_string(v) && counting(v)
            }) by {
                lemma_seen(place, q, w, s);
                let v = measured(q, *of, below);
                assert(worth(w, a, s, Value::Int(0int)));
                assert(worth(w, b, s, v) && counting(v));
                lemma_calculated(Operator::Subtract, q, Value::Int(0), v, Kinds::Any, Kinds::Any);
                assert(worth(w, r, s, applied(q, Operator::Subtract, Value::Int(0), Kinds::Any, v, Kinds::Any)));
            }
        }
        r
    }

    /// A part of a calculation: a number, or nothing.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
        ensures
            final(self).as_before(*old(self)),
            has_value(old(self).place(*cols), r, Ty::Num, |q: Asked| measured(q, *of, old(self).depth as nat)),
        decreases room(old(self).depth as nat), 11nat,
    )]
    fn measure(&mut self, of: &Expr, cols: &Columns) -> Term {
        let at = of.at;
        proof_decl! {
            let ghost place = old(self).place(*cols);
            let ghost depth = old(self).depth as nat;
        }
        if matches!(self.kind(of, self.depth, cols), Ty::Num) && !is_a_call(of) {
            return self.value(of, cols).0;
        }
        let value = self.bound(of, cols);
        proof_decl! { let ghost given = value; }
        let made = cast::number(value);
        proof_decl! { let ghost first = made; }
        let r = term(&self.s, made, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies ({
                let v = measured(q, *of, depth);
                worth(w, r, s, v) && one_string(v) && counting(v)
            }) by {
                lemma_seen(place, q, w, s);
                let n = meaning::numeric(q, *of, depth);
                let u = choose|u: Value| #[trigger] worth(w, given, s, u) && one_string(u)
                    && !(u is Bool) && counted(u) == counted(n) && double(u) == double(n);
                assert(q.cols == cols.layout());
                assert(!counts(q, *of, depth));
                lemma_double_kind(u);
                lemma_double_is_real(n);
                assert(worth(w, first, s, double(n)));
                super::numbers::made::lemma_placed_worth(w, r, first, s, double(n));
            }
        }
        r
    }

    /// A side of an order: what reads as the same number as the value that has to be one,
    /// and is no boolean.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
        ensures
            final(self).as_before(*old(self)),
            forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s) ==>
                exists|u: Value| #[trigger] worth(w, r, s, u) && one_string(u) && !(u is Bool)
                    && counted(u) == counted(meaning::numeric(q, *of, old(self).depth as nat))
                    && double(u) == double(meaning::numeric(q, *of, old(self).depth as nat)),
        decreases room(old(self).depth as nat), 10nat,
    )]
    #[expect(clippy::collapsible_if, reason = "Verus has no `let` in a condition")]
    fn bound(&mut self, of: &Expr, cols: &Columns) -> Term {
        proof_decl! {
            let ghost place = old(self).place(*cols);
            let ghost depth = old(self).depth as nat;
        }
        if self.depth < DEPTH {
            if let Kind::Parameter(parameter) = &of.is {
                return self.needed_bound(parameter, cols, of.at);
            }
        }
        let (read, ty) = self.value(of, cols);
        proof_decl! { let ghost given = read; }
        let r = if matches!(ty, Ty::Num) {
            read
        } else {
            self.no_bool(read, of.at)
        };
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies
                exists|u: Value| #[trigger] worth(w, r, s, u) && one_string(u) && !(u is Bool)
                    && counted(u) == counted(meaning::numeric(q, *of, depth))
                    && double(u) == double(meaning::numeric(q, *of, depth)) by {
                let v = meaning::value(q, *of, depth);
                assert(worth(w, given, s, v));
                lemma_no_bool(v);
                assert(worth(w, r, s, no_bool(v)));
            }
        }
        r
    }

    /// A chain of operators that calculate, from the left.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
            chained(parts@, ops@),
            calculates(ops@[0]),
        ensures
            final(self).as_before(*old(self)),
            has_value(old(self).place(*cols), r, Ty::Num, |q: Asked| folded(q, parts@, ops@, ops@.len(), old(self).depth as nat)),
        decreases room(old(self).depth as nat), 7nat,
    )]
    fn calculation_of(
        &mut self,
        parts: &[Expr],
        ops: &[Operator],
        cols: &Columns,
        at: ByteSpan,
    ) -> Term {
        proof_decl! {
            let ghost was = *self;
            let ghost place = old(self).place(*cols);
            let ghost depth = old(self).depth as nat;
        }
        self.depth += 1;
        let mut left = self.measure(&parts[0], cols);
        self.depth -= 1;
        let mut i = 0;
        proof! {
            assert forall|j: int| 0 <= j < ops@.len() implies calculates(#[trigger] ops@[j]) by {}
            lemma_first_part(place, left, parts@, ops@, depth);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                crate::cql::steps::pending_holds(),
                i <= ops@.len(),
                parts@.len() == ops@.len() + 1,
                forall|j: int| 0 <= j < ops@.len() ==> calculates(#[trigger] ops@[j]),
                was == *old(self),
                self.as_before(was),
                was.depth < DEPTH,
                depth == was.depth,
                place == was.place(*cols),
                worth_so_far(place, left, parts@, ops@, i as nat, depth),
            decreases ops@.len() - i,
        ))]
        while i < ops.len() {
            left = self.with_next(left, parts, ops, i, cols, at);
            i += 1;
        }
        proof! { lemma_every_part(place, left, parts@, ops@, depth); }
        left
    }

    /// The calculation of what is so far and the part after it.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
            i < ops@.len(),
            i < usize::MAX,
            parts@.len() == ops@.len() + 1,
            forall|j: int| 0 <= j < ops@.len() ==> calculates(#[trigger] ops@[j]),
            worth_so_far(old(self).place(*cols), left, parts@, ops@, i as nat, old(self).depth as nat),
        ensures
            final(self).as_before(*old(self)),
            worth_so_far(old(self).place(*cols), r, parts@, ops@, (i + 1) as nat, old(self).depth as nat),
        decreases room(old(self).depth as nat), 6nat,
    )]
    fn with_next(
        &mut self,
        left: Term,
        parts: &[Expr],
        ops: &[Operator],
        i: usize,
        cols: &Columns,
        at: ByteSpan,
    ) -> Term {
        self.depth += 1;
        let right = self.measure(&parts[i + 1], cols);
        self.depth -= 1;
        proof_decl! { let ghost (a, b) = (left, right); }
        let r = self.calculation(ops[i], left, right, at);
        proof! {
            lemma_so_far(old(self).place(*cols), parts@, ops@, i as nat, old(self).depth as nat, a, b, r);
        }
        r
    }

    /// The conditions that a comparison is `true` and that it is `false`. It is neither
    /// where a side is missing, or is no number and has to be one.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
            chained(parts@, ops@),
            !calculates(ops@[0]),
        ensures
            final(self).as_before(*old(self)),
            decides(old(self).place(*cols), r, |q: Asked| folded(q, parts@, ops@, 1, old(self).depth as nat)),
        decreases room(old(self).depth as nat), 7nat,
    )]
    fn comparison(
        &mut self,
        parts: &[Expr],
        ops: &[Operator],
        cols: &Columns,
        at: ByteSpan,
    ) -> (Predicate, Predicate) {
        if matches!(ops[0], Operator::Eq | Operator::Ne) {
            self.likeness(parts, ops, cols, at)
        } else {
            self.ranking(parts, ops, cols, at)
        }
    }

    /// The same of `==` and `!=`.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
            chained(parts@, ops@),
            ops@[0] is Eq || ops@[0] is Ne,
        ensures
            final(self).as_before(*old(self)),
            decides(old(self).place(*cols), r, |q: Asked| folded(q, parts@, ops@, 1, old(self).depth as nat)),
        decreases room(old(self).depth as nat), 6nat,
    )]
    fn likeness(
        &mut self,
        parts: &[Expr],
        ops: &[Operator],
        cols: &Columns,
        at: ByteSpan,
    ) -> (Predicate, Predicate) {
        proof_decl! {
            let ghost place = old(self).place(*cols);
            let ghost depth = old(self).depth as nat;
            let ghost says = |q: Asked| folded(q, parts@, ops@, 1, depth);
        }
        let op = ops[0];
        proof! {
            assert(ops@.len() == 1) by {
                if ops@.len() != 1 {
                    assert(calculates(ops@[0]));
                }
            }
        }
        let below = self.depth + 1;
        let one = self.kind(&parts[0], below, cols);
        let other = self.kind(&parts[1], below, cols);
        self.depth += 1;
        let (a, ka) = self.value(&parts[0], cols);
        let (b, kb) = self.value(&parts[1], cols);
        self.depth -= 1;
        proof_decl! { let ghost (x, y) = (a, b); }
        // What the vendor gives for a call may be of another kind than is known of it.
        let a = (a, matches!(ka, Ty::Num));
        let b = (b, matches!(kb, Ty::Num));
        let (same, different) = self.alike(a, one, b, other, cols, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies ({
                let v = says(q);
                let is = if op is Eq { same } else { different };
                let isnt = if op is Eq { different } else { same };
                (v is Bool || v is Missing) && true_when(w, is, s, v == Value::Bool(true))
                    && true_when(w, isnt, s, v == Value::Bool(false))
            }) by {
                lemma_seen(place, q, w, s);
                let u = meaning::value(q, parts@[0], depth + 1);
                let v = meaning::value(q, parts@[1], depth + 1);
                assert(worth(w, x, s, u) && one_string(u) && (ka is Num ==> counting(u)));
                assert(worth(w, y, s, v) && one_string(v) && (kb is Num ==> counting(v)));
                assert(meaning::kind(q, parts@[0], depth + 1) == known(one));
                assert(meaning::kind(q, parts@[1], depth + 1) == known(other));
                assert(worth(w, a.0, s, u) && worth(w, b.0, s, v));
                assert(true_when(w, same, s, equal(q, u, known(one), v, known(other))));
                lemma_likeness(q, parts@, ops@, depth, known(one), known(other));
            }
        }
        if matches!(op, Operator::Eq) {
            (same, different)
        } else {
            (different, same)
        }
    }

    /// The same of an order.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
            chained(parts@, ops@),
            !calculates(ops@[0]),
            !(ops@[0] is Eq),
            !(ops@[0] is Ne),
        ensures
            final(self).as_before(*old(self)),
            decides(old(self).place(*cols), r, |q: Asked| folded(q, parts@, ops@, 1, old(self).depth as nat)),
        decreases room(old(self).depth as nat), 6nat,
    )]
    fn ranking(
        &mut self,
        parts: &[Expr],
        ops: &[Operator],
        cols: &Columns,
        at: ByteSpan,
    ) -> (Predicate, Predicate) {
        proof_decl! {
            let ghost place = old(self).place(*cols);
            let ghost depth = old(self).depth as nat;
            let ghost says = |q: Asked| folded(q, parts@, ops@, 1, depth);
        }
        let op = ops[0];
        proof! {
            assert(ops@.len() == 1) by {
                if ops@.len() != 1 {
                    assert(calculates(ops@[0]));
                }
            }
        }
        self.depth += 1;
        let a = self.bound(&parts[0], cols);
        let b = self.bound(&parts[1], cols);
        self.depth -= 1;
        proof_decl! { let ghost (x, y) = (a, b); }
        let (is, isnt) = match op {
            Operator::Lt => (Op::Lt, Op::Ge),
            Operator::Le => (Op::Le, Op::Gt),
            Operator::Gt => (Op::Gt, Op::Le),
            _ => (Op::Ge, Op::Lt),
        };
        proof_decl! { let ghost both = (is, isnt); }
        let yes = self.beside(twice(&a), is, twice(&b), As::Number, at);
        let yes = signed(yes, op);
        let no = self.beside(a, isnt, b, As::Number, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies ({
                let v = says(q);
                (v is Bool || v is Missing) && true_when(w, yes, s, v == Value::Bool(true))
                    && true_when(w, no, s, v == Value::Bool(false))
            }) by {
                reveal_with_fuel(folded, 1);
                let m = meaning::numeric(q, parts@[0], depth + 1);
                let n = meaning::numeric(q, parts@[1], depth + 1);
                let u = choose|u: Value| #[trigger] worth(w, x, s, u) && one_string(u)
                    && !(u is Bool) && counted(u) == counted(m) && double(u) == double(m);
                let v = choose|u: Value| #[trigger] worth(w, y, s, u) && one_string(u)
                    && !(u is Bool) && counted(u) == counted(n) && double(u) == double(n);
                let ka = meaning::kind(q, parts@[0], depth + 1);
                let kb = meaning::kind(q, parts@[1], depth + 1);
                lemma_opposite(q, op, u, ka, v, kb);
                lemma_order_counts(q, op, u, v, m, n, ka, kb);
                assert(says(q) == applied(q, op, m, ka, n, kb));
                assert(both == orders(op));
            }
        }
        (yes, no)
    }

    /// The conditions that two values are the same, and that they are there and are not.
    /// Each side comes with whether it is known to be no boolean.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, u: Value, v: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, a.0, s, u), worth(w, b.0, s, v)]
                self.place(*cols).sees(q, w, s) && worth(w, a.0, s, u) && worth(w, b.0, s, v) && one_string(u) && one_string(v)
                    && (a.1 ==> !(u is Bool)) && (b.1 ==> !(v is Bool))
                    ==> true_when(w, r.0, s, equal(q, u, known(one), v, known(other)))
                        && true_when(w, r.1, s, there(u) && there(v) && !equal(q, u, known(one), v, known(other))),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the columns are what the proof speaks of")
    )]
    fn alike(
        &self,
        a: (Term, bool),
        one: Ty,
        b: (Term, bool),
        other: Ty,
        cols: &Columns,
        at: ByteSpan,
    ) -> (Predicate, Predicate) {
        let (a, a_sure) = a;
        let (b, b_sure) = b;
        proof_decl! { let ghost (x, y) = (a, b); }
        let there_both = self.both_there(twice(&a), twice(&b), at);
        // A text that the query writes is compared as one, before a number is as one.
        let same = if matches!(one, Ty::Str) || matches!(other, Ty::Str) {
            self.beside(a, Op::Eq(None), b, As::Str, at)
        } else if matches!(one, Ty::Num) || matches!(other, Ty::Num) {
            let a = if a_sure { a } else { self.no_bool(a, at) };
            let b = if b_sure { b } else { self.no_bool(b, at) };
            proof_decl! { let ghost (c, d) = (a, b); }
            let same = self.beside(a, Op::Eq(None), b, As::Number, at);
            proof! {
                assert forall|q: Asked, w: World, s: Scope, u: Value, v: Value|
                    #![trigger self.place(*cols).sees(q, w, s), worth(w, x, s, u), worth(w, y, s, v)]
                    self.place(*cols).sees(q, w, s) && worth(w, x, s, u) && worth(w, y, s, v) && one_string(u) && one_string(v)
                        && (a_sure ==> !(u is Bool)) && (b_sure ==> !(v is Bool))
                        implies true_when(w, same, s, meaning::same_number(u, v)) by {
                    lemma_no_bool(u);
                    lemma_no_bool(v);
                    assert(worth(w, c, s, no_bool(u)) && worth(w, d, s, no_bool(v)));
                    assert(stands(Op::Eq(None), As::Number, no_bool(u), no_bool(v)) == meaning::same_number(u, v));
                }
            }
            same
        } else if matches!(one, Ty::Bool) || matches!(other, Ty::Bool) {
            self.beside(a, Op::Eq(None), b, As::Str, at)
        } else {
            self.beside_openly(a, b, at)
        };
        let same = signed(same, Operator::Eq);
        let not = placed::not(&self.s, both_times(&same), at);
        proof_decl! { let ghost (both, isnt) = (there_both, not); }
        let different = placed::both(&self.s, there_both, not, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, u: Value, v: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, x, s, u), worth(w, y, s, v)]
                self.place(*cols).sees(q, w, s) && worth(w, x, s, u) && worth(w, y, s, v) && one_string(u) && one_string(v)
                    && (a_sure ==> !(u is Bool)) && (b_sure ==> !(v is Bool))
                    implies true_when(w, same, s, equal(q, u, known(one), v, known(other)))
                        && true_when(w, different, s, there(u) && there(v) && !equal(q, u, known(one), v, known(other))) by {
                lemma_seen(self.place(*cols), q, w, s);
                assert(true_when(w, same, s, equal(q, u, known(one), v, known(other))));
                assert(true_when(w, both, s, there(u) && there(v)));
                assert(true_when(w, isnt, s, !equal(q, u, known(one), v, known(other))));
            }
        }
        (same, different)
    }

    /// The conditions that say which way `!` turns an expression: whether it is taken as
    /// true, and whether as false.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
        ensures
            final(self).as_before(*old(self)),
            both_ways(old(self).place(*cols), r, |q: Asked| meaning::value(q, *expr, old(self).depth as nat)),
        decreases room(old(self).depth as nat), (if expr.is is Not && old(self).depth < DEPTH { 6nat } else { 12nat }),
    )]
    fn answers(&mut self, expr: &Expr, cols: &Columns) -> (Predicate, Predicate) {
        let at = expr.at;
        proof_decl! {
            let ghost place = old(self).place(*cols);
            let ghost depth = old(self).depth as nat;
        }
        if self.depth < DEPTH {
            match &expr.is {
                Kind::Paren(of) => {
                    if let Given::Expr(x) = &of.is {
                        self.depth += 1;
                        let r = self.answers(x, cols);
                        self.depth -= 1;
                        proof! {
                            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies
                                meaning::value(q, *expr, depth) == meaning::value(q, *x, depth + 1) by {
                                lemma_inside(q, *expr, depth);
                            }
                        }
                        return r;
                    }
                }
                // A `!` counts for two, as `not` does.
                Kind::Not(of) => {
                    self.depth += 2;
                    let (yes, no) = self.answers(of, cols);
                    self.depth -= 2;
                    proof! {
                        assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies
                            true_when(w, no, s, turned(meaning::value(q, *expr, depth)).0)
                                && true_when(w, yes, s, turned(meaning::value(q, *expr, depth)).1) by {
                            let v = meaning::value(q, **of, depth + 2);
                            assert(true_when(w, yes, s, turned(v).0) && true_when(w, no, s, turned(v).1));
                            lemma_not(q, *expr, depth);
                            lemma_turned_back(v);
                        }
                    }
                    return (no, yes);
                }
                Kind::Binary(parts, ops) => {
                    if is_chain(parts.as_slice(), ops.as_slice()) && !adds_up(ops[0]) {
                        return self.compares(expr, parts.as_slice(), ops.as_slice(), cols);
                    }
                }
                Kind::Call(call) if filters(call.name.as_str()) => {
                    let r = self.passed_or_not(expr, call, cols);
                    proof! {
                        assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies ({
                            let v = meaning::value(q, *expr, depth);
                            true_when(w, r.0, s, turned(v).0) && true_when(w, r.1, s, turned(v).1)
                        }) by {
                            lemma_as_decided(meaning::value(q, *expr, depth));
                        }
                    }
                    return r;
                }
                _ => {}
            }
        }
        let value = self.value(expr, cols).0;
        proof_decl! { let ghost given = value; }
        let r = self.asks(value, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies ({
                let v = meaning::value(q, *expr, depth);
                true_when(w, r.0, s, turned(v).0) && true_when(w, r.1, s, turned(v).1)
            }) by {
                assert(worth(w, given, s, meaning::value(q, *expr, depth)));
            }
        }
        r
    }

    /// The two answers of a comparison, as `!` turns it.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
            chain_of(*expr) == Some((parts@, ops@)),
            chained(parts@, ops@),
            !calculates(ops@[0]),
        ensures
            final(self).as_before(*old(self)),
            both_ways(old(self).place(*cols), r, |q: Asked| meaning::value(q, *expr, old(self).depth as nat)),
        decreases room(old(self).depth as nat), 8nat,
    )]
    fn compares(
        &mut self,
        expr: &Expr,
        parts: &[Expr],
        ops: &[Operator],
        cols: &Columns,
    ) -> (Predicate, Predicate) {
        proof_decl! {
            let ghost place = old(self).place(*cols);
            let ghost depth = old(self).depth as nat;
        }
        let r = self.comparison(parts, ops, cols, expr.at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies ({
                let v = meaning::value(q, *expr, depth);
                true_when(w, r.0, s, turned(v).0) && true_when(w, r.1, s, turned(v).1)
            }) by {
                lemma_chain(q, *expr, depth);
                let v = folded(q, parts@, ops@, 1, depth);
                assert(true_when(w, r.0, s, v == Value::Bool(true)) && true_when(w, r.1, s, v == Value::Bool(false)));
                lemma_as_decided(v);
            }
        }
        r
    }

    /// An expression as a condition.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
        ensures
            final(self).as_before(*old(self)),
            forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s) ==>
                true_when(w, r, s, truth(q, *expr, old(self).depth as nat)),
        decreases room(old(self).depth as nat), 14nat,
    )]
    pub(super) fn predicate(&mut self, expr: &Expr, cols: &Columns) -> Predicate {
        if self.depth >= DEPTH {
            return self.boxed_test(expr.at, "expression", Why::Unsupported, cols);
        }
        proof_decl! {
            let ghost place = old(self).place(*cols);
            let ghost depth = old(self).depth as nat;
        }
        match &expr.is {
            Kind::Paren(of) => {
                if let Given::Expr(x) = &of.is {
                    self.depth += 1;
                    let r = self.predicate(x, cols);
                    self.depth -= 1;
                    proof! {
                        assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies
                            truth(q, *expr, depth) == truth(q, *x, depth + 1) by {
                            lemma_inside(q, *expr, depth);
                        }
                    }
                    return r;
                }
            }
            Kind::Not(of) => return self.denied(expr, of, cols),
            _ => {}
        }
        self.plainly(expr, cols)
    }

    /// `!a` as a condition.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
            denies(*expr) == Some(*of),
        ensures
            final(self).as_before(*old(self)),
            forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s) ==>
                true_when(w, r, s, truth(q, *expr, old(self).depth as nat)),
        decreases room(old(self).depth as nat), 13nat,
    )]
    fn denied(&mut self, expr: &Expr, of: &Expr, cols: &Columns) -> Predicate {
        proof_decl! {
            let ghost place = old(self).place(*cols);
            let ghost depth = old(self).depth as nat;
        }
        // What is `true` or `false` by its form: `!` turns whether it holds.
        if matches!(self.kind(of, self.depth + 2, cols), Ty::Bool) {
            self.depth += 2;
            let inner = self.predicate(of, cols);
            self.depth -= 2;
            proof_decl! { let ghost given = inner; }
            let r = placed::not(&self.s, inner, expr.at);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s)
                    implies true_when(w, r, s, truth(q, *expr, depth)) by {
                    assert(q.cols == cols.layout());
                    assert(meaning::kind(q, *of, depth + 2) is Bool);
                    assert(true_when(w, given, s, truth(q, *of, depth + 2)));
                    lemma_not(q, *expr, depth);
                }
            }
            return r;
        }
        let (yes, _) = self.answers(expr, cols);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s)
                implies true_when(w, yes, s, truth(q, *expr, depth)) by {
                assert(q.cols == cols.layout());
                let v = meaning::value(q, *expr, depth);
                assert(!(meaning::kind(q, *of, depth + 2) is Bool));
                lemma_not(q, *expr, depth);
                lemma_negated_is_decided(q, *expr, depth);
                lemma_decided_truth(v);
            }
        }
        yes
    }

    /// What is no `!` and stands in no parentheses, as a condition.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
            denies(*expr) is None,
            inside(*expr) is None,
        ensures
            final(self).as_before(*old(self)),
            forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s) ==>
                true_when(w, r, s, truth(q, *expr, old(self).depth as nat)),
        decreases room(old(self).depth as nat), 13nat,
    )]
    fn plainly(&mut self, expr: &Expr, cols: &Columns) -> Predicate {
        proof_decl! {
            let ghost place = old(self).place(*cols);
            let ghost depth = old(self).depth as nat;
        }
        match &expr.is {
            Kind::Binary(parts, ops) => {
                if is_chain(parts.as_slice(), ops.as_slice()) && !adds_up(ops[0]) {
                    let (yes, _) = self.comparison(parts.as_slice(), ops.as_slice(), cols, expr.at);
                    proof! {
                        assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s)
                            implies true_when(w, yes, s, truth(q, *expr, depth)) by {
                            let v = folded(q, parts@, ops@, 1, depth);
                            lemma_truth(q, *expr, depth);
                            lemma_chain(q, *expr, depth);
                            assert(true_when(w, yes, s, v == Value::Bool(true)));
                            lemma_decided_truth(v);
                        }
                    }
                    return yes;
                }
            }
            Kind::Call(call) if filters(call.name.as_str()) => {
                let test = self.call_holds(call, cols);
                proof! {
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s)
                        implies true_when(w, test, s, truth(q, *expr, depth)) by {
                        lemma_truth(q, *expr, depth);
                        lemma_filtered(q, *expr, depth);
                        lemma_decided_truth(meaning::value(q, *expr, depth));
                    }
                }
                return test;
            }
            _ => {}
        }
        let value = self.value(expr, cols).0;
        proof_decl! { let ghost given = value; }
        let r = self.reads_as(value, "true", expr.at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s)
                implies true_when(w, r, s, truth(q, *expr, depth)) by {
                let v = meaning::value(q, *expr, depth);
                lemma_truth(q, *expr, depth);
                assert(worth(w, given, s, v) && one_string(v));
                assert((boolean(v) == Some(true)) == (as_text(v) == Some("true"@)));
            }
        }
        r
    }

    /// The value given to a parameter that takes a value: a bare word is its text.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
        ensures
            final(self).as_before(*old(self)),
            has_value(old(self).place(*cols), r.0, r.1, |q: Asked| meaning::arg_value(q, *arg, old(self).depth as nat)),
        decreases room(old(self).depth as nat), 10nat,
    )]
    pub(super) fn arg_text(&mut self, arg: &Arg, cols: &Columns) -> (Term, Ty) {
        let at = arg.at;
        if self.depth >= DEPTH {
            return self.unsaid(at, cols);
        }
        match &arg.is {
            Given::Expr(expr) | Given::With(expr, _) => self.value(expr, cols),
            Given::Assign(of) => self.value(&of.value, cols),
            Given::Word(_, word) => (self.a_text(word.as_str(), at), Ty::Any),
        }
    }

    /// The value given to a parameter that takes an expression: a bare word is a field,
    /// but for a number, `true` and `false`.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
        ensures
            final(self).as_before(*old(self)),
            has_value(old(self).place(*cols), r.0, r.1, |q: Asked| expr_arg(q, *arg, old(self).depth as nat)),
        decreases room(old(self).depth as nat), 11nat,
    )]
    pub(super) fn arg_value(&mut self, arg: &Arg, cols: &Columns) -> (Term, Ty) {
        let at = arg.at;
        let Given::Word(raw, name) = &arg.is else {
            return self.arg_text(arg, cols);
        };
        if self.depth >= DEPTH {
            return self.unsaid(at, cols);
        }
        let word = raw.as_str();
        if writes_number(characters(word).as_slice()) {
            self.a_number(word, at)
        } else if word == "true" || word == "false" {
            (self.a_truth(word == "true", at), Ty::Bool)
        } else {
            self.a_field(name.as_str(), cols, at)
        }
    }

    /// A call in an expression as a value, or its box. One with `as` is its box: `as` names
    /// the column that a stage writes, and an expression writes none.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
        ensures
            final(self).as_before(*old(self)),
            has_value(old(self).place(*cols), r.0, r.1, worth_in_expression(*call, old(self).depth as nat)),
        decreases room(old(self).depth as nat), 7nat,
    )]
    fn call_worth(&mut self, call: &Call, cols: &Columns) -> (Term, Ty) {
        if given(call, "as").is_none() {
            let of = self.function_worth(call, cols);
            if let Some(value) = of {
                return value;
            }
        }
        (self.boxed_worth(call, cols), Ty::Any)
    }

    /// The box of a call as a value: what LogScale gives for it, asked with the values of
    /// its arguments, which stand one deeper than it.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
        ensures
            final(self).as_before(*old(self)),
            has_value(old(self).place(*cols), r, Ty::Any, vendors_worth(*call, old(self).depth as nat)),
        decreases room(old(self).depth as nat), 4nat,
    )]
    pub(super) fn boxed_worth(&mut self, call: &Call, cols: &Columns) -> Term {
        proof_decl! {
            let ghost place = old(self).place(*cols);
            let ghost depth = old(self).depth as nat;
        }
        let more = self.arguments(call, cols);
        proof_decl! { let ghost values = call_told_of(*call, depth); }
        proof_with! { Ghost(values) }
        let r = self.boxed_answer(call.at, call.name.as_str(), more, cols);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies
                worth(w, r, s, vendors_worth(*call, depth)(q)) && one_string(vendors_worth(*call, depth)(q)) by {
                assert(values(q) == arg_values(q, call.name@, args_of(*call), depth));
            }
        }
        r
    }

    /// A call of a filter as a condition, or its box: what LogScale says of the call, asked
    /// with the values of its arguments, which stand one deeper than it. A `regex()` with
    /// named groups is its box: no page says where in an expression their fields would go.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
            is_filter(call.name@),
        ensures
            final(self).as_before(*old(self)),
            forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s) ==>
                true_when(w, r, s, expression_holds(q, *call, old(self).depth as nat)),
        decreases room(old(self).depth as nat), 4nat,
    )]
    fn call_holds(&mut self, call: &Call, cols: &Columns) -> Predicate {
        proof_decl! {
            let ghost place = old(self).place(*cols);
            let ghost depth = old(self).depth as nat;
        }
        if let Some(test) = self.call_told(call, cols) {
            return self.as_negated(test, call);
        }
        let more = self.arguments(call, cols);
        proof_decl! { let ghost values = call_told_of(*call, depth); }
        proof_with! { Ghost(values) }
        let test = self.boxed_filter(call.at, call.name.as_str(), more, cols);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies
                true_when(w, test, s, expression_holds(q, *call, depth) != call.negated) by {
                lemma_vendors_hold(place, *call, depth, q);
            }
        }
        self.as_negated(test, call)
    }

    /// Whether a filter's call holds, before the `!` it may have, where that is said here.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
        ensures
            final(self).as_before(*old(self)),
            r matches Some(p) ==> forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s) ==>
                true_when(w, p, s, expression_holds(q, *call, old(self).depth as nat) != call.negated),
            r is None ==> is_vendors(old(self).place(*cols), *call, old(self).depth as nat),
        decreases room(old(self).depth as nat), 3nat,
    )]
    fn call_told(&mut self, call: &Call, cols: &Columns) -> Option<Predicate> {
        proof_decl! {
            let ghost place = old(self).place(*cols);
            let ghost depth = old(self).depth as nat;
        }
        // "No page says what `!` makes of" a `regex()` that keeps every event.
        if call.negated && call.name.as_str() == "regex" {
            let strict = turned_on(call, "strict", true);
            if !matches!(strict, Some(true)) {
                proof! {
                    reveal(crate::cql::passing::flag_unsaid);
                    lemma_is_vendors(place, *call, depth);
                }
                return None;
            }
        }
        let outcome = self.call_passes(call, cols);
        proof! {
            if outcome is None {
                lemma_is_vendors(place, *call, depth);
            }
        }
        let test = outcome?;
        proof! {
            lemma_said_of(*call, depth);
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies
                true_when(w, test, s, expression_holds(q, *call, depth) != call.negated) by {
                assert(call_said(q, *call, depth));
            }
        }
        Some(test)
    }

    /// A call as it stands, with the `!` before it.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, x: bool| #[trigger] true_when(w, test, s, x) ==> true_when(w, r, s, x != call.negated),
    )]
    fn as_negated(&self, test: Predicate, call: &Call) -> Predicate {
        if call.negated {
            self.not_at(test, call.at, call.at)
        } else {
            test
        }
    }

    /// What a box of a call is told of its arguments: the value of each.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
        ensures
            final(self).as_before(*old(self)),
            told_of(old(self).place(*cols), r@, call_told_of(*call, old(self).depth as nat)),
        decreases room(old(self).depth as nat), 3nat,
    )]
    fn arguments(&mut self, call: &Call, cols: &Columns) -> Vec<Argument> {
        proof_decl! {
            let ghost was = *self;
            let ghost place = old(self).place(*cols);
            let ghost depth = old(self).depth as nat;
        }
        let mut r = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                crate::cql::steps::pending_holds(),
                i <= call.args@.len(),
                r@.len() == i,
                self.as_before(was),
                was == *old(self),
                was.depth < DEPTH,
                depth == was.depth,
                place == was.place(*cols),
                forall|q: Asked, w: World, s: Scope, j: int|
                    #![trigger place.sees(q, w, s), r@[j]]
                    place.sees(q, w, s) && 0 <= j < i ==> argument_worth(w, r@[j], s, meaning::told_value(q, takes_field(call.name@, call.args@[j].0@), call.args@[j].1, depth + 1)),
            decreases call.args@.len() - i
        ))]
        while i < call.args.len() {
            let (name, value) = &call.args[i];
            let names = names_a_field(call, name.as_str());
            let told = self.argument_told(name, names, value, cols);
            r.push(told);
            i += 1;
        }
        proof! {
            let values = call_told_of(*call, depth);
            assert forall|q: Asked, w: World, s: Scope, j: int|
                #![trigger place.sees(q, w, s), r@[j]]
                place.sees(q, w, s) && 0 <= j < r@.len() implies argument_worth(w, r@[j], s, values(q)[j]) by {
                assert(args_of(*call)[j] == (call.args@[j].0@, call.args@[j].1));
            }
        }
        r
    }

    /// One argument of a box, by its name where the catalogue has one for it.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
        ensures
            final(self).as_before(*old(self)),
            forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s) ==>
                argument_worth(w, r, s, meaning::told_value(q, names, *value, old(self).depth as nat + 1)),
        decreases room(old(self).depth as nat), 2nat,
    )]
    fn argument_told(&mut self, name: &str, names: bool, value: &Arg, cols: &Columns) -> Argument {
        self.depth += 1;
        let of = self.arg_told(value, names, cols);
        self.depth -= 1;
        let of = placed::term(&self.s, of, value.at);
        let name = if name.is_empty() { "unnamed" } else { name };
        Argument::Named(name.to_owned(), of)
    }

    /// What a box is told of one argument: the value of the field it names, where it names
    /// one, else its own, and of `[…]` those of its items.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
        ensures
            final(self).as_before(*old(self)),
            forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s) ==>
                worth(w, r, s, meaning::told_value(q, names, *arg, old(self).depth as nat)),
        decreases room(old(self).depth as nat), 11nat,
    )]
    fn arg_told(&mut self, arg: &Arg, names: bool, cols: &Columns) -> Term {
        proof_decl! {
            let ghost was = *self;
            let ghost place = old(self).place(*cols);
            let ghost depth = old(self).depth as nat;
        }
        if self.depth >= DEPTH {
            return self.unsaid(arg.at, cols).0;
        }
        if names {
            let written = match &arg.is {
                Given::Expr(expr) => match &expr.is {
                    Kind::Name(name) | Kind::Text(name) => Some(name),
                    _ => None,
                },
                Given::Word(_, word) => Some(word),
                _ => None,
            };
            if let Some(name) = written {
                return self.read(name.as_str(), cols, arg.at).0;
            }
        }
        let items = match &arg.is {
            Given::Expr(expr) => match &expr.is {
                Kind::Array(items) => Some(items),
                _ => None,
            },
            _ => None,
        };
        let Some(items) = items else {
            return self.arg_text(arg, cols).0;
        };
        let mut all = Vec::new();
        let mut i = 0;
        self.depth += 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                crate::cql::steps::pending_holds(),
                i <= items@.len(),
                all@.len() == i,
                self.query == was.query,
                self.plans() == was.plans(),
                self.depth == was.depth + 1,
                was == *old(self),
                was.depth < DEPTH,
                depth == was.depth,
                place == was.place(*cols),
                forall|q: Asked, w: World, s: Scope, j: int|
                    #![trigger place.sees(q, w, s), all@[j]]
                    place.sees(q, w, s) && 0 <= j < i ==> worth(w, all@[j], s, meaning::told_value(q, names, items@[j], depth + 1)),
            decreases items@.len() - i
        ))]
        while i < items.len() {
            let one = self.arg_told(&items[i], names, cols);
            all.push(one);
            i += 1;
        }
        self.depth -= 1;
        proof_decl! { let ghost given = all@; }
        let made = list_call("list", all);
        proof_decl! { let ghost first = made; }
        let r = self.stated(made, arg.at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies
                worth(w, r, s, meaning::told_value(q, names, *arg, depth)) by {
                let values = meaning::told_items(q, names, items@, depth);
                lemma_list(w.env, values);
                lemma_call_worth(w, first, means::Function::List, given, s, values, Value::List(present(values)));
            }
        }
        r
    }

    /// A value as a number, which a text that reads as none is not.
    #[verus_spec(r =>
        ensures
            ty is Num ==> r == value,
            !(ty is Num) ==> forall|w: World, s: Scope, v: Value| #[trigger] worth(w, value, s, v) ==> worth(w, r, s, double(v)),
    )]
    pub(super) fn numeric(&self, value: Term, ty: Ty, at: ByteSpan) -> Term {
        if matches!(ty, Ty::Num) {
            return value;
        }
        proof_decl! { let ghost given = value; }
        let value = self.no_bool(value, at);
        proof_decl! { let ghost cleared = value; }
        let made = cast::number(value);
        proof_decl! { let ghost first = made; }
        let r = self.stated(made, at);
        proof! {
            assert forall|w: World, s: Scope, v: Value| #[trigger] worth(w, given, s, v) implies worth(w, r, s, double(v)) by {
                lemma_double_kind(v);
                assert(worth(w, cleared, s, no_bool(v)));
                assert(worth(w, first, s, double(v)));
            }
        }
        r
    }
}

verus! {

/// Whether a filter's call holds where the vendor says so, asked with its arguments.
#[verifier::opaque]
spec fn is_vendors(of: Place, call: Call, depth: nat) -> bool {
    forall|q: Asked|
        q.cols == of.cols ==> (#[trigger] expression_holds(q, call, depth) != call.negated)
            == says_so(
            q.env,
            call.name@,
            form_args(q, call.at) + arg_values(q, call.name@, args_of(call), depth),
        )
}

/// The vendor's answer for a call as a value, asked with its arguments.
pub(super) open spec fn vendors_worth(call: Call, depth: nat) -> spec_fn(Asked) -> Value {
    |q: Asked| vendors_value(q, call.name@, args_of(call), call.at, depth)
}

/// What the call of a function that is no filter is worth in an expression.
spec fn worth_in_expression(call: Call, depth: nat) -> spec_fn(Asked) -> Value {
    |q: Asked|
        if argument(args_of(call), "as"@) is Some {
            vendors_value(q, call.name@, args_of(call), call.at, depth)
        } else {
            call_value(q, call, depth)
        }
}

/// The values of a call's arguments, of each row.
spec fn call_told_of(call: Call, depth: nat) -> Told {
    |q: Asked| arg_values(q, call.name@, args_of(call), depth)
}

/// What the box of such a call says of a row.
proof fn lemma_vendors_hold(of: Place, call: Call, depth: nat, q: Asked)
    requires
        is_vendors(of, call, depth),
        q.cols == of.cols,
    ensures
        says_so(q.env, call.name@, form_args(q, call.at) + call_told_of(call, depth)(q)) == (
        expression_holds(q, call, depth) != call.negated),
{
    reveal(is_vendors);
}

/// It does where nothing is said of it here, or its groups would be fields.
proof fn lemma_is_vendors(of: Place, call: Call, depth: nat)
    requires
        depth < DEPTH,
        ({
            ||| is_left(of, call, depth)
            ||| meaning::adds_fields(call)
            ||| call.negated && call.name@ == "regex"@ && forall|q: Asked| #[trigger]
                meaning::flag(q, args_of(call), "strict"@, true) != Some(true)
        }),
    ensures
        is_vendors(of, call, depth),
{
    reveal(is_vendors);
    lemma_said_of(call, depth);
    assert forall|q: Asked| q.cols == of.cols implies (#[trigger] expression_holds(q, call, depth)
        != call.negated) == says_so(
        q.env,
        call.name@,
        form_args(q, call.at) + arg_values(q, call.name@, args_of(call), depth),
    ) by {
        assert(is_left(of, call, depth) ==> !call_said(q, call, depth));
        assert(call.negated && call.name@ == "regex"@ && meaning::flag(
            q,
            args_of(call),
            "strict"@,
            true,
        ) != Some(true) || is_left(of, call, depth) || meaning::adds_fields(call));
    }
}

/// A filter's call in an expression holds where it is said to, and where nothing is said
/// of it, or its groups would be fields, where the vendor says so.
proof fn lemma_said_of(call: Call, depth: nat)
    requires
        depth < DEPTH,
    ensures
        forall|q: Asked|
            #![trigger expression_holds(q, call, depth)]
            ({
                let turns = call.negated && call.name@ == "regex"@ ==> meaning::flag(
                    q,
                    args_of(call),
                    "strict"@,
                    true,
                ) == Some(true);
                let held = expression_holds(q, call, depth) != call.negated;
                if !meaning::adds_fields(call) && turns && call_said(q, call, depth) {
                    held == says_call(call, false, depth)(q)
                } else {
                    held == says_so(
                        q.env,
                        call.name@,
                        form_args(q, call.at) + arg_values(q, call.name@, args_of(call), depth),
                    )
                }
            }),
{
}

/// What `!` gives is one of the two ways, or nothing.
proof fn lemma_negated_is_decided(q: Asked, expr: Expr, depth: nat)
    requires
        depth < DEPTH,
        expr.is is Not,
    ensures
        ({
            let v = meaning::value(q, expr, depth);
            &&& v is Bool || v is Missing
            &&& turned(v) == (v == Value::Bool(true), v == Value::Bool(false))
        }),
{
    let v = meaning::value(q, expr, depth);
    lemma_turned(v == Value::Bool(true), v == Value::Bool(false));
    assert(v == either(v == Value::Bool(true), v == Value::Bool(false)));
}

} // verus!

/// Whether a name has a star in it.
#[verus_spec(r => ensures r == name@.contains('*'))]
pub(in crate::cql) fn starred(name: &str) -> bool {
    let letters = characters(name);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            letters@ == name@,
            i <= letters@.len(),
            forall|j: int| 0 <= j < i ==> letters@[j] != '*',
        decreases letters@.len() - i,
    ))]
    while i < letters.len() {
        if letters[i] == '*' {
            return true;
        }
        i += 1;
    }
    false
}
