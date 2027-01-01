//! What a query computes of what it writes, `length("ab") + 1`, where Elasticsearch's
//! answer is known: it works that out before it asks anything, so a side beside it stands
//! beside the literal it comes to.

#[cfg(verus_keep_ghost)]
use crate::eql::meaning::Asked;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::{planned, planned_null, unknown_side, written_of};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::constants::{
    comes, is_cut_plainly, kept, known_call, known_constant, known_run, known_step, run_comes,
    stands_after,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{
    all_worked, astral, between_of, calc_of, calculated as java_calculated, called, combined,
    computed, found_between, from_end, index_of, is_numeric, is_whole, lemma_each_len,
    lemma_literal_node, lemma_under_number, literal_in, may, may_after, may_be_signed, may_each,
    may_write, minus, minus_after, minus_each, named_after, names_a_field, numeric, place_in,
    places_from, reads, run_made, run_may, run_minus, run_names, run_type, run_types, sliced,
    some_argument_stops, some_names, some_operand_stops, stops, string_of, strings_of,
    substring_of, text_in, too_long, type_in, under_zero, with_zero, worked, worked_each, writes,
};
#[cfg(verus_keep_ghost)]
use crate::eql::value::lemma_finite;
use crate::eql::value::{Literal, MINUS, written};
#[cfg(verus_keep_ghost)]
use crate::esql::value::Ty;
#[cfg(verus_keep_ghost)]
use crate::indexed::{Written, itself};
use crate::texts::number::double;
#[cfg(verus_keep_ghost)]
use crate::told::{self, there};
use opentide_eql::reading::{Calc, Expr, Says};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{lemma_parts_smaller, parts_of};
use opentide_mir::spelled::characters;
use opentide_mir::{Operation, Value as Read, arithmetic, divide, modulo};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{all_texts, between, length};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text as text_of_value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Op;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{
    Operation as Op2, arithmetic as numbers, divide as quotient_of, is_finite, modulo as remainder,
    nearest, real_value,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, said};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{find, joined, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Text, Value, key, keys, listed, one, scaled, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, TextUnit};
use opentide_semantics::words::{Quotient, Whole};
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::computed::lemma_computed_signed;
use super::kinds::real_of;
#[cfg(verus_keep_ghost)]
use super::kinds::{is_sound, lemma_nearest_finite};
#[cfg(verus_keep_ghost)]
use super::script::{
    lemma_calculation_shape, lemma_calculation_sign, lemma_calculation_value, lemma_no_reads,
};
#[cfg(verus_keep_ghost)]
use super::script::{lemma_no_all_reads, lemma_no_run_reads, lemma_text_names};
use super::shape::{
    calculation, divides_by_a_literal as is_divisor, has_null, literal_of, reads_a_field,
};
#[cfg(verus_keep_ghost)]
use super::shape::{lemma_names, lemma_null_written};

/// What a query computes comes to: the value, the sign that Java carries with a number, and
/// whether it carries one.
#[verus_verify]
pub(super) struct Came {
    value: Literal,
    minus: bool,
    may: bool,
}

verus! {

/// The type of a value that a query writes or computes.
pub(super) open spec fn type_of_value(v: Value) -> Ty {
    match v {
        Value::Int(_) => Ty::Long,
        Value::Real(_) => Ty::Double,
        Value::Str(_) => Ty::Text,
        Value::Bool(_) => Ty::Bool,
        _ => Ty::Unknown,
    }
}

/// Whether it says this value, with this sign and of this type.
pub(super) closed spec fn says(c: Came, v: Value, minus: bool, may: bool, ty: Ty) -> bool {
    &&& itself(c.value.means()) == v && c.may == may && ty == type_of_value(v)
    &&& is_numeric(v) || v is Str || v is Bool
    &&& may ==> v is Real
    &&& is_numeric(v) ==> c.minus == minus
    &&& is_sound(c.value) && c.value.means() == written_of(v)
}

/// Whether it says what an expression comes to.
pub(super) open spec fn came(q: Asked, of: Expr, c: Came) -> bool {
    says(c, comes(q, of), minus(q, of, Seq::empty()), may(q, of), type_in(q, of))
}

/// The literal that an operand is, as the query writes it.
spec fn literal_at(of: Option<&Literal>) -> Option<Written> {
    match of {
        Some(of) => Some(of.means()),
        None => None,
    }
}

/// What an operator gives of two numbers.
spec fn stepped(q: Asked, op: Calc, a: Came, b: Came, next: Expr) -> Value {
    combined(
        q,
        op,
        itself(a.value.means()),
        itself(b.value.means()),
        type_of_value(itself(a.value.means())),
        type_of_value(itself(b.value.means())),
        next,
    )
}

/// The sign that is carried after it.
spec fn step_minus(
    q: Asked,
    op: Calc,
    a: Came,
    b: Came,
    first: Option<Written>,
    next: Expr,
    v: Value,
) -> bool {
    minus_after(
        q,
        op,
        a.minus,
        b.minus,
        may_write(op, a.may, b.may, first, literal_in(next)),
        numeric(type_of_value(itself(a.value.means())), type_of_value(itself(b.value.means()))),
        v,
    )
}

/// A number as this module has one.
spec fn is_number(c: Came) -> bool {
    let v = itself(c.value.means());
    is_numeric(v) && (c.may ==> v is Real)
}

/// What two numbers come to, where an operator may stand between them.
spec fn result_of(op: Calc, a: Value, b: Value) -> Value {
    match op {
        Calc::Add => numbers(Op2::Add, a, b),
        Calc::Subtract => numbers(Op2::Subtract, a, b),
        Calc::Multiply => numbers(Op2::Multiply, a, b),
        Calc::Divide => quotient_of(
            a,
            b,
            if a is Real || b is Real {
                Quotient::Real
            } else {
                Quotient::Truncate
            },
        ),
        Calc::Modulo => remainder(a, b, Whole::Truncate),
    }
}

/// That is what the module computes.
proof fn lemma_stepped(q: Asked, op: Calc, a: Came, b: Came, next: Expr)
    requires
        is_number(a),
        is_number(b),
        stands_after(op, next),
    ensures
        stepped(q, op, a, b, next) == result_of(
            op,
            itself(a.value.means()),
            itself(b.value.means()),
        ),
{
    hide(numbers);
    hide(quotient_of);
    hide(remainder);
}

/// It is a number of the type of the two, or nothing.
proof fn lemma_result(op: Calc, a: Value, b: Value)
    requires
        is_numeric(a),
        is_numeric(b),
    ensures
        ({
            let v = result_of(op, a, b);
            &&& v is Missing || is_numeric(v) && (v is Int) == (a is Int && b is Int)
            &&& v matches Value::Real(bits) ==> is_finite(bits)
        }),
{
    assert forall|n: int, d: int|
        #![trigger real_value(n, d)]
        real_value(n, d) is Missing || (real_value(n, d) matches Value::Real(bits) && is_finite(
            bits,
        )) by {
        if nearest(n, d) is Some {
            lemma_nearest_finite(n, d);
        }
    }
}

/// Whether an operator may stand between two numbers and this is what it gives: a value that
/// Elasticsearch computes too.
spec fn took(op: Calc, a: Came, b: Came, first: Option<Written>, next: Expr, c: Came) -> bool {
    let (x, y) = (itself(a.value.means()), itself(b.value.means()));
    let v = itself(c.value.means());
    let ty = numeric(type_of_value(x), type_of_value(y));
    &&& stands_after(op, next) && kept(v) && is_numeric(v)
    &&& v == result_of(op, x, y) && ty == type_of_value(v)
    &&& is_sound(c.value) && c.value.means() == written_of(v)
    &&& c.may == may_after(op, a.may, b.may, first, literal_in(next), ty)
    &&& forall|q: Asked| #[trigger] step_minus(q, op, a, b, first, next, v) == c.minus
}

/// Minus zero is not below 0, as a test finds it.
proof fn lemma_under_nought(q: Asked)
    ensures
        !under_zero(q, Value::Real(0x8000_0000_0000_0000u64)),
{
    let v = Value::Real(0x8000_0000_0000_0000u64);
    let zero = seq![Value::Int(0)];
    let lt = told::plain(Op::Lt, Case::Exact);
    assert(two_to(52) == 0x10_0000_0000_0000 && two_to(63) == 0x8000_0000_0000_0000) by (compute);
    assert(scaled(0x8000_0000_0000_0000u64) == 0) by {
        reveal_with_fuel(two_to, 2);
        assert(0x8000_0000_0000_0000u64 as nat / two_to(52) % 2048 == 0);
        assert(0x8000_0000_0000_0000u64 as nat % two_to(52) == 0);
    }
    reveal_with_fuel(key, 2);
    reveal_with_fuel(keys, 2);
    let all = listed(one(v));
    assert(all =~= seq![v]);
    assert(key(v) == Key::Number(0));
    assert(0int * two_to(1074) == 0) by (nonlinear_arith);
    assert(key(Value::Int(0)) == Key::Number(0));
    assert(compare(q.env, q.own, lt, all[0], zero[0]) == said(false));
}

/// A text does not take more UTF-16 units than two for each character, and as many as it has
/// characters where each takes one.
proof fn lemma_units(s: Text, unit: TextUnit)
    ensures
        length(s, TextUnit::Char) == s.len(),
        s.len() <= length(s, TextUnit::Utf16),
        is_cut_plainly(s) ==> length(s, TextUnit::Utf16) == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_units(s.drop_last(), unit);
        assert(is_cut_plainly(s) ==> is_cut_plainly(s.drop_last()));
        assert(is_cut_plainly(s) ==> s[s.len() - 1] as int <= 0xFFFF);
    }
}

/// No place cuts through a character of such a text.
proof fn lemma_not_astral(q: Asked, s: Text)
    requires
        is_cut_plainly(s),
    ensures
        !astral(q, Value::Str(s)),
{
    lemma_units(s, TextUnit::Char);
    let n = s.len() as int;
    let v = Value::Int(n);
    let gt = told::plain(Op::Gt, Case::Exact);
    reveal_with_fuel(key, 2);
    reveal_with_fuel(keys, 2);
    let all = listed(one(v));
    assert(all =~= seq![v]);
    assert(compare(q.env, q.own, gt, v, v) == said(false));
}

// Of parts that name no field ---------------------------------------------------
/// The operands of a run that names no field are each worked out by itself.
proof fn lemma_each_alone(q: Asked, rest: Seq<(Calc, Expr)>, i: int)
    requires
        !run_names(rest),
        0 <= i < rest.len(),
    ensures
        ({
            let none = Seq::<Value>::empty();
            let next = rest[i].1;
            &&& worked_each(q, rest, none).len() == rest.len()
            &&& minus_each(q, rest, none).len() == rest.len()
            &&& may_each(q, rest).len() == rest.len()
            &&& worked_each(q, rest, none)[i] == comes(q, next)
            &&& minus_each(q, rest, none)[i] == minus(q, next, none)
            &&& may_each(q, rest)[i] == may(q, next)
        }),
    decreases rest.len(),
{
    let none = Seq::<Value>::empty();
    lemma_each_len(q, rest, none);
    lemma_no_run_reads(rest.drop_last());
    assert(none.skip(0) =~= none && none.take(0) =~= none);
    if i < rest.len() - 1 {
        lemma_each_alone(q, rest.drop_last(), i);
    }
}

/// The arguments of a call that names no field too.
proof fn lemma_all_alone(q: Asked, args: Seq<Expr>, i: int)
    requires
        !some_names(args),
        0 <= i < args.len(),
    ensures
        all_worked(q, args, Seq::empty()).len() == args.len(),
        all_worked(q, args, Seq::empty())[i] == comes(q, args[i]),
    decreases args.len(),
{
    let none = Seq::<Value>::empty();
    let before = args.drop_last();
    lemma_no_all_reads(before);
    assert(none.skip(0) =~= none && none.take(0) =~= none);
    if before.len() > 0 {
        if i < before.len() {
            lemma_all_alone(q, before, i);
        } else {
            lemma_all_alone(q, before, 0);
        }
    }
}

/// The sign of a run after some of its operators.
spec fn run_signed(q: Asked, first: Expr, rest: Seq<(Calc, Expr)>, n: nat) -> bool {
    let none = Seq::<Value>::empty();
    run_minus(
        q,
        minus(q, first, none),
        comes(q, first),
        may(q, first),
        literal_in(first),
        type_in(q, first),
        rest,
        minus_each(q, rest, none),
        worked_each(q, rest, none),
        may_each(q, rest),
        n,
    )
}

/// Whether it carries one.
spec fn run_carried(q: Asked, first: Expr, rest: Seq<(Calc, Expr)>, n: nat) -> bool {
    run_may(q, may(q, first), literal_in(first), type_in(q, first), rest, may_each(q, rest), n)
}

/// Whether it says what a run has come to after some of its operators.
spec fn run_said(q: Asked, first: Expr, rest: Seq<(Calc, Expr)>, n: nat, c: Came) -> bool {
    says(
        c,
        run_comes(q, first, rest, n),
        run_signed(q, first, rest, n),
        run_carried(q, first, rest, n),
        run_type(type_in(q, first), run_types(q, rest.take(n as int))),
    )
}

/// The literal on the left of an operator: only the first has one.
spec fn first_literal(first: Expr, n: nat) -> Option<Written> {
    if n == 0 {
        literal_in(first)
    } else {
        None
    }
}

/// A run before its first operator is its first operand.
proof fn lemma_run_starts(q: Asked, first: Expr, rest: Seq<(Calc, Expr)>, c: Came)
    requires
        came(q, first, c),
    ensures
        run_said(q, first, rest, 0, c),
{
    assert(rest.take(0) =~= Seq::<(Calc, Expr)>::empty());
}

/// And one operator later it is what that gives.
proof fn lemma_run_steps(q: Asked, first: Expr, rest: Seq<(Calc, Expr)>, n: nat, a: Came, b: Came)
    requires
        !run_names(rest),
        n < rest.len(),
        run_said(q, first, rest, n, a),
        came(q, rest[n as int].1, b),
        is_numeric(itself(a.value.means())),
        is_numeric(itself(b.value.means())),
    ensures
        ({
            let (op, next) = rest[n as int];
            let ty = numeric(
                type_of_value(itself(a.value.means())),
                type_of_value(itself(b.value.means())),
            );
            let v = run_comes(q, first, rest, n + 1);
            &&& v == stepped(q, op, a, b, next)
            &&& run_signed(q, first, rest, n + 1) == step_minus(
                q,
                op,
                a,
                b,
                first_literal(first, n),
                next,
                v,
            )
            &&& run_carried(q, first, rest, n + 1) == may_after(
                op,
                a.may,
                b.may,
                first_literal(first, n),
                literal_in(next),
                ty,
            )
            &&& run_type(type_in(q, first), run_types(q, rest.take(n + 1 as int))) == ty
        }),
{
    hide(combined);
    hide(may_write);
    hide(minus_after);
    lemma_each_alone(q, rest, n as int);
    assert(rest.take(n + 1 as int).drop_last() =~= rest.take(n as int));
    assert(rest.take(n + 1 as int).last() == rest[n as int]);
    let types = run_types(q, rest.take(n as int));
    assert(run_types(q, rest.take(n + 1 as int)) == types.push(type_in(q, rest[n as int].1)));
    assert(types.push(type_in(q, rest[n as int].1)).drop_last() =~= types);
}

} // verus!

/// Whether a number is below 0, as a test of the module finds it.
#[verus_spec(r =>
    requires
        is_numeric(itself(of.means())),
    ensures
        forall|q: Asked| #[trigger] under_zero(q, itself(of.means())) == r,
)]
fn is_under(of: &Literal) -> bool {
    proof! {
        assert forall|q: Asked| #[trigger] under_zero(q, itself(of.means())) == match itself(of.means()) {
            Value::Int(n) => n < 0,
            Value::Real(bits) => bits > 0x8000_0000_0000_0000u64,
            _ => false,
        } by {
            lemma_under_nought(q);
            if itself(of.means()) != Value::Real(0x8000_0000_0000_0000u64) {
                lemma_under_number(q, itself(of.means()));
            }
        }
    }
    match of {
        Literal::Int(n) => *n < 0,
        Literal::Real(x, _) => x.to_bits() > MINUS,
        _ => false,
    }
}

/// Whether it is a value that Elasticsearch computes too.
#[verus_spec(r => ensures r == kept(itself(of.means())))]
fn is_kept(of: &Literal) -> bool {
    match of {
        Literal::Int(n) => -0x8000_0000 <= *n && *n <= 0x7fff_ffff,
        Literal::Real(..) | Literal::Text(_) => true,
        _ => false,
    }
}

#[verus_verify]
impl Came {
    /// Whether it is a number.
    #[verus_spec(r => ensures r == is_numeric(itself(self.value.means())))]
    fn is_number(&self) -> bool {
        matches!(self.value, Literal::Int(_) | Literal::Real(..))
    }

    /// Whether it is a double.
    #[verus_spec(r => ensures r == itself(self.value.means()) is Real)]
    fn is_double(&self) -> bool {
        matches!(self.value, Literal::Real(..))
    }
}

/// Whether an operator writes a sign.
#[verus_spec(r =>
    ensures
        r == may_write(op, a.may, b.may, literal_at(first), literal_at(next)),
)]
fn writes_sign(
    op: Calc,
    a: &Came,
    b: &Came,
    first: Option<&Literal>,
    next: Option<&Literal>,
) -> bool {
    let (above, not_below) = match first {
        Some(of) => (of.is_above_zero(), of.is_above_zero() || of.is_zero()),
        None => (false, false),
    };
    let (by_above, by_not_below) = match next {
        Some(of) => (of.is_above_zero(), of.is_above_zero() || of.is_zero()),
        None => (false, false),
    };
    let kept = by_above && (a.may || not_below);
    match op {
        Calc::Multiply if kept => a.may,
        Calc::Multiply if above && (b.may || by_not_below) => b.may,
        Calc::Divide if kept => a.may,
        Calc::Multiply | Calc::Divide | Calc::Modulo => true,
        Calc::Add => a.may && b.may,
        Calc::Subtract => a.may,
    }
}

/// A number as arithmetic takes it.
#[verus_spec(r =>
    requires
        is_numeric(itself(of.means())),
    ensures
        match r {
            Read::Int(n) => itself(of.means()) == Value::Int(n as int),
            Read::Real(bits) => itself(of.means()) == Value::Real(bits),
            _ => false,
        },
)]
fn read(of: &Literal) -> Read {
    match of {
        Literal::Int(n) => Read::Int(*n),
        Literal::Real(x, _) => Read::Real(x.to_bits()),
        _ => Read::Missing,
    }
}

/// What two numbers come to, where that is a number.
#[verus_spec(r =>
    requires
        is_number(*a),
        is_number(*b),
    ensures
        ({
            let (x, y) = (itself(a.value.means()), itself(b.value.means()));
            match r {
                Some(of) => itself(of.means()) == result_of(op, x, y) && is_sound(of) && (of is Int
                    || of is Real) && (of is Int) == (x is Int && y is Int) && of.means()
                    == written_of(itself(of.means())),
                None => result_of(op, x, y) is Missing,
            }
        }),
)]
fn calculated(op: Calc, a: &Came, b: &Came) -> Option<Literal> {
    verus_exec_expr! { { hide(numbers); hide(quotient_of); hide(remainder); hide(is_finite); } };
    let broken = a.is_double() || b.is_double();
    let (left, right) = (read(&a.value), read(&b.value));
    proof! { lemma_result(op, itself(a.value.means()), itself(b.value.means())); }
    let to = match op {
        Calc::Add => arithmetic(Operation::Add, &left, &right),
        Calc::Subtract => arithmetic(Operation::Subtract, &left, &right),
        Calc::Multiply => arithmetic(Operation::Multiply, &left, &right),
        Calc::Divide => {
            let how = if broken {
                Quotient::Real
            } else {
                Quotient::Truncate
            };
            divide(&left, &right, how)
        }
        Calc::Modulo => modulo(&left, &right, Whole::Truncate),
    };
    match to {
        Read::Int(n) => Some(Literal::Int(n)),
        Read::Real(bits) => {
            let x = double(bits);
            proof! { lemma_finite(x); }
            Some(real_of(x))
        }
        _ => None,
    }
}

/// What an operator gives of two numbers, of which the query may write each as a literal.
#[verus_spec(r =>
    requires
        is_number(*a),
        is_number(*b),
    ensures
        match r {
            Some(c) => took(op, *a, *b, literal_at(first), *next, c),
            None => stands_after(op, *next) ==> !kept(
                result_of(op, itself(a.value.means()), itself(b.value.means())),
            ),
        },
)]
fn step(op: Calc, a: &Came, b: &Came, first: Option<&Literal>, next: &Expr) -> Option<Came> {
    if matches!(op, Calc::Divide | Calc::Modulo) && !is_divisor(next) {
        return None;
    }
    let value = calculated(op, a, b)?;
    if !is_kept(&value) {
        return None;
    }
    let under = is_under(&value);
    let next = literal_of(next);
    let written = writes_sign(op, a, b, first, next.as_ref());
    let whole = !a.is_double() && !b.is_double();
    let minus = if whole || !written {
        under
    } else {
        match op {
            Calc::Multiply | Calc::Divide => a.minus != b.minus,
            Calc::Modulo => a.minus,
            Calc::Add => under || a.minus && b.minus,
            Calc::Subtract => under || a.minus && !b.minus,
        }
    };
    Some(Came {
        value,
        minus,
        may: !whole && written,
    })
}

// Texts ----------------------------------------------------------------------
verus! {

/// What each of some says.
spec fn values_said(all: Seq<Came>) -> Seq<Value> {
    Seq::new(all.len(), |i: int| itself(all[i].value.means()))
}

/// The text of each.
spec fn texts_said(all: Seq<Came>) -> Seq<Text> {
    Seq::new(all.len(), |i: int| text_of_value(itself(all[i].value.means()))->0)
}

/// One text more stands after those before it.
proof fn lemma_joined_more(parts: Seq<Text>, more: Text)
    ensures
        joined(parts.push(more), Seq::empty()) == joined(parts, Seq::empty()) + more,
{
    let none = Seq::<char>::empty();
    assert(parts.push(more).drop_last() =~= parts);
    if parts.len() == 0 {
        assert(none + more =~= more);
    } else {
        assert(joined(parts, none) + none =~= joined(parts, none));
    }
}

/// Values that each have a text have those texts.
proof fn lemma_all_have_texts(values: Seq<Value>, texts: Seq<Text>)
    requires
        values.len() == texts.len(),
        forall|i: int|
            0 <= i < values.len() ==> text_of_value(#[trigger] values[i]) == Some(texts[i]),
    ensures
        all_texts(values) == Some(texts),
    decreases values.len(),
{
    if values.len() > 0 {
        let (before, said) = (values.drop_last(), texts.drop_last());
        assert forall|i: int| 0 <= i < before.len() implies text_of_value(#[trigger] before[i])
            == Some(said[i]) by {
            assert(before[i] == values[i]);
        }
        lemma_all_have_texts(before, said);
        assert(values.last() == values[values.len() - 1]);
        assert(said.push(texts.last()) =~= texts);
    } else {
        assert(texts =~= Seq::<Text>::empty());
    }
}

/// The start of a text takes no more units than the text.
proof fn lemma_less_units(s: Text, n: int)
    requires
        0 <= n <= s.len(),
    ensures
        length(s.take(n), TextUnit::Utf16) <= length(s, TextUnit::Utf16),
    decreases s.len(),
{
    if n < s.len() {
        lemma_less_units(s.drop_last(), n);
        assert(s.drop_last().take(n) =~= s.take(n));
    } else {
        assert(s.take(n) =~= s);
    }
}

/// The start of a text and one character more.
proof fn lemma_one_more(s: Text, n: int)
    requires
        0 <= n < s.len(),
    ensures
        s.take(n + 1).drop_last() == s.take(n),
        s.take(n + 1).last() == s[n],
        s.take(n + 1).len() == n + 1,
{
    assert(s.take(n + 1).drop_last() =~= s.take(n));
}

/// Whether this is what a function of texts gives for what its arguments say, where that is
/// known, and nothing where it is not.
spec fn gives(
    name: Text,
    folded: bool,
    args: Seq<Expr>,
    given: Seq<Came>,
    r: Option<Literal>,
) -> bool {
    forall|q: Asked|
        #![trigger known_call(q, name, folded, args)]
        all_came(q, args, given) ==> {
            let v = called(q, name, folded, args, values_said(given));
            match r {
                Some(of) => {
                    &&& known_call(q, name, folded, args) && kept(v)
                    &&& v == itself(of.means()) && of.means() == written_of(v)
                    &&& if name == "length"@ {
                        of is Int
                    } else {
                        of is Text
                    }
                },
                None => !(known_call(q, name, folded, args) && kept(v)),
            }
        }
}

/// Whether each of some says what an argument comes to.
spec fn all_came(q: Asked, args: Seq<Expr>, given: Seq<Came>) -> bool {
    &&& args.len() == given.len()
    &&& forall|i: int| 0 <= i < args.len() ==> #[trigger] came(q, args[i], given[i])
}

} // verus!

/// The text of a value that is not a double.
#[verus_spec(r =>
    requires
        !(of is Null),
    ensures
        match r {
            Some(text) => !(of is Real) && text_of_value(itself(of.means())) == Some(text@),
            None => of is Real,
        },
)]
fn text_of_literal(of: &Literal) -> Option<String> {
    match of {
        Literal::Text(text) => Some(text.clone()),
        Literal::Int(n) => Some(written(*n)),
        Literal::Bool(true) => Some("true".to_owned()),
        Literal::Bool(false) => Some("false".to_owned()),
        Literal::Real(..) | Literal::Null => None,
    }
}

/// The texts of some values, one after the other.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < all@.len() ==> !((#[trigger] all@[i]).value is Null),
    ensures
        match r {
            Some(text) => text@ == joined(texts_said(all@), Seq::empty()) && forall|i: int|
                0 <= i < all@.len() ==> !((#[trigger] all@[i]).value is Real) && text_of_value(
                    itself(all@[i].value.means()),
                ) is Some,
            None => exists|i: int| 0 <= i < all@.len() && (#[trigger] all@[i]).value is Real,
        },
)]
fn one_after_another(all: &[Came]) -> Option<String> {
    let mut out = String::new();
    let mut i = 0;
    proof! { assert(texts_said(all@).take(0) =~= Seq::<Text>::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|j: int| 0 <= j < all@.len() ==> !((#[trigger] all@[j]).value is Null),
            out@ == joined(texts_said(all@).take(i as int), Seq::empty()),
            forall|j: int|
                0 <= j < i ==> !((#[trigger] all@[j]).value is Real) && text_of_value(
                    itself(all@[j].value.means()),
                ) is Some,
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let text = text_of_literal(&all[i].value)?;
        proof! {
            let texts = texts_said(all@);
            assert(texts.take(i + 1) =~= texts.take(i as int).push(text@));
            lemma_joined_more(texts.take(i as int), text@);
        }
        out.push_str(&text);
        i += 1;
    }
    proof! { assert(texts_said(all@).take(all@.len() as int) =~= texts_said(all@)); }
    Some(out)
}

/// `concat` and `string` of values that are known.
#[verus_spec(r =>
    requires
        name@ == "concat"@ || name@ == "string"@,
        args@.len() == given@.len(),
        forall|i: int| 0 <= i < given@.len() ==> !((#[trigger] given@[i]).value is Null),
    ensures
        gives(name@, folded, args@, given@, r),
)]
fn joined_call(name: &str, folded: bool, args: &[Expr], given: &[Came]) -> Option<Literal> {
    // What they give is a lemma's to say.
    verus_exec_expr! { { hide(called); hide(joined); hide(text_of_value); hide(came); hide(gives); } };
    proof! { lemma_text_names(); }
    if folded || name == "string" && args.len() != 1 {
        proof! { reveal(gives); }
        return None;
    }
    let text = one_after_another(given);
    proof_decl! { let ghost joins = text; }
    #[expect(clippy::manual_map, reason = "the proof reads both arms")]
    let r = match text {
        Some(text) => Some(Literal::Text(text)),
        None => None,
    };
    proof! { lemma_joined_gives(name@, folded, args@, given@, joins, r); }
    r
}

/// The UTF-16 units of a text, up to the most that Java counts.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => n == length(text@, TextUnit::Utf16) && 0 <= n <= 0x7fff_ffff,
            None => length(text@, TextUnit::Utf16) > 0x7fff_ffff,
        },
)]
fn units_of(text: &str) -> Option<i64> {
    let all = characters(text);
    let mut out: i64 = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == text@,
            i <= all@.len(),
            out == length(text@.take(i as int), TextUnit::Utf16),
            0 <= out <= 0x7fff_ffff,
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof! {
            lemma_one_more(text@, i as int);
            lemma_less_units(text@, i + 1);
        }
        out += if (all[i] as u32) < 0x1_0000 { 1 } else { 2 };
        if out > 0x7fff_ffff {
            return None;
        }
        i += 1;
    }
    proof! { assert(text@.take(i as int) =~= text@); }
    Some(out)
}

/// `length` of a text.
#[verus_spec(r =>
    requires
        args@.len() == given@.len(),
    ensures
        gives("length"@, folded, args@, given@, r),
)]
fn length_call(folded: bool, args: &[Expr], given: &[Came]) -> Option<Literal> {
    proof! { lemma_text_names(); }
    if folded || args.len() != 1 {
        return None;
    }
    proof! {
        assert forall|q: Asked| #[trigger] all_came(q, args@, given@) implies comes(q, args@[0])
            == itself(given@[0].value.means()) by {
            assert(came(q, args@[0], given@[0]));
        }
        assert(values_said(given@)[0] == itself(given@[0].value.means()));
    }
    let Literal::Text(text) = &given[0].value else {
        return None;
    };
    let n = units_of(text)?;
    Some(Literal::Int(n))
}

/// A place counted from the end where it is negative, and at least 0.
#[verus_spec(r =>
    requires
        -0x8000_0000 <= at <= 0x7fff_ffff,
        0 <= len <= 0x7fff_ffff,
    ensures
        r == from_end(at as int, len as int),
)]
fn counted_from_end(at: i64, len: i64) -> i64 {
    if at >= 0 {
        at
    } else if len + at < 0 {
        0
    } else {
        len + at
    }
}

/// How many characters a text has, where each takes one UTF-16 unit.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => n == all@.len() && is_cut_plainly(all@),
            None => !is_cut_plainly(all@),
        },
)]
fn plain_length(all: &[char]) -> Option<i64> {
    let mut n: i64 = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            n == i,
            n <= 0x7fff_ffff,
            forall|j: int| 0 <= j < i ==> (#[trigger] all@[j]) as int <= 0xFFFF,
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if n == 0x7fff_ffff || all[i] as u32 > 0xFFFF {
            return None;
        }
        n += 1;
        i += 1;
    }
    Some(n)
}

/// The characters of such a text from one place to another.
#[verus_spec(r =>
    requires
        is_cut_plainly(all@),
    ensures
        r@ == between(all@, TextUnit::Utf16, from as int, to as int),
)]
fn cut_out(all: &[char], from: i64, to: i64) -> String {
    let mut out = String::new();
    let mut here: i64 = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            here == i,
            is_cut_plainly(all@),
            here == length(all@.take(i as int), TextUnit::Utf16),
            out@ == between(all@.take(i as int), TextUnit::Utf16, from as int, to as int),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof! { lemma_one_more(all@, i as int); }
        if from <= here && here < to {
            out.push(all[i]);
        }
        here += 1;
        i += 1;
    }
    proof! { assert(all@.take(i as int) =~= all@); }
    out
}

/// The place an argument writes.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => place_in(*of) == Some(n as int) && -0x8000_0000 <= n <= 0x7fff_ffff,
            None => place_in(*of) is None,
        },
)]
fn place_of(of: &Expr) -> Option<i64> {
    match literal_of(of) {
        Some(Literal::Int(n @ -0x8000_0000..=0x7fff_ffff)) => Some(n),
        _ => None,
    }
}

/// The text an argument writes, where it is not empty.
#[verus_spec(r =>
    ensures
        match r {
            Some(text) => text_in(*of) == Some(text@),
            None => text_in(*of) is None,
        },
)]
fn side_of(of: &Expr) -> Option<Vec<char>> {
    let Some(Literal::Text(text)) = literal_of(of) else {
        return None;
    };
    let all = characters(&text);
    if all.is_empty() { None } else { Some(all) }
}

/// `substring` of a text whose characters no place cuts through.
#[verus_spec(r =>
    requires
        args@.len() == given@.len(),
    ensures
        gives("substring"@, folded, args@, given@, r),
)]
fn substring_call(folded: bool, args: &[Expr], given: &[Came]) -> Option<Literal> {
    proof! { lemma_text_names(); }
    if folded || args.len() != 2 && args.len() != 3 {
        return None;
    }
    proof! {
        assert forall|q: Asked| #[trigger] all_came(q, args@, given@) implies comes(q, args@[0])
            == itself(given@[0].value.means()) by {
            assert(came(q, args@[0], given@[0]));
        }
        assert(values_said(given@)[0] == itself(given@[0].value.means()));
    }
    let Literal::Text(text) = &given[0].value else {
        return None;
    };
    let all = characters(text);
    let len = plain_length(&all)?;
    let start = place_of(&args[1])?;
    let from = counted_from_end(start, len);
    let to = if args.len() == 3 {
        let stop = place_of(&args[2])?;
        counted_from_end(stop, len)
    } else {
        len
    };
    let out = if from >= to {
        String::new()
    } else {
        cut_out(&all, from, to)
    };
    proof! {
        assert forall|q: Asked| !#[trigger] astral(q, Value::Str(text@)) by {
            lemma_not_astral(q, text@);
        }
        lemma_units(text@, TextUnit::Char);
        assert(out@ =~= sliced(text@, place_in(args@[1])->0, if args@.len() == 3 { place_in(args@[2]) } else { None }));
    }
    Some(Literal::Text(out))
}

/// Whether a text stands in another at a place.
#[verus_spec(r =>
    requires
        at <= all@.len(),
    ensures
        r == starts(all@.skip(at as int), part@),
)]
fn stands_at(all: &[char], part: &[char], at: usize) -> bool {
    let size = all.len();
    if part.len() > size - at {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            size == all@.len(),
            i <= part@.len() <= size - at,
            forall|j: int| 0 <= j < i ==> part@[j] == #[trigger] all@.skip(at as int)[j],
        decreases part@.len() - i,
    ))]
    while i < part.len() {
        proof! { assert(all@.skip(at as int)[i as int] == all@[at + i]); }
        if all[at + i] != part[i] {
            proof! {
                assert(all@.skip(at as int).take(part@.len() as int)[i as int] == all@[at + i]);
            }
            return false;
        }
        i += 1;
    }
    proof! { assert(all@.skip(at as int).take(part@.len() as int) =~= part@); }
    true
}

/// The first place from one on where a text stands in another.
#[verus_spec(r =>
    requires
        from <= all@.len(),
    ensures
        match r {
            Some(at) => find(all@, part@, from as nat) == Some(at as nat) && from <= at && at
                + part@.len() <= all@.len(),
            None => find(all@, part@, from as nat) is None,
        },
)]
fn first_place(all: &[char], part: &[char], from: usize) -> Option<usize> {
    let mut at = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at <= all@.len(),
            find(all@, part@, from as nat) == find(all@, part@, at as nat),
        decreases all@.len() - at,
    ))]
    loop {
        if stands_at(all, part, at) {
            return Some(at);
        }
        if at == all.len() {
            proof! { assert(find(all@, part@, at as nat + 1) is None); }
            return None;
        }
        at += 1;
    }
}

/// The characters from one place to another as a text.
#[verus_spec(r =>
    requires
        from <= to <= all@.len(),
    ensures
        r@ == all@.subrange(from as int, to as int),
)]
fn text_from(all: &[char], from: usize, to: usize) -> String {
    let mut out = String::new();
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to <= all@.len(),
            out@ == all@.subrange(from as int, i as int),
        decreases to - i,
    ))]
    while i < to {
        out.push(all[i]);
        i += 1;
        proof! { assert(out@ =~= all@.subrange(from as int, i as int)); }
    }
    out
}

/// What stands between two texts in a third.
#[verus_spec(r =>
    ensures
        r@ == found_between(text@, left@, right@, false, false),
)]
fn text_between(text: &str, left: &[char], right: &[char]) -> String {
    let all = characters(text);
    let Some(at) = first_place(&all, left, 0) else {
        return String::new();
    };
    proof! {
        assert(vstd::std_specs::vec::spec_vec_len(&all) == all@.len());
        assert(at + left@.len() <= all@.len());
    }
    let start = at + left.len();
    let Some(stop) = first_place(&all, right, start) else {
        return String::new();
    };
    text_from(&all, start, stop)
}

/// `between` of a text.
#[verus_spec(r =>
    requires
        args@.len() == given@.len(),
    ensures
        gives("between"@, folded, args@, given@, r),
)]
fn between_call(folded: bool, args: &[Expr], given: &[Came]) -> Option<Literal> {
    proof! { lemma_text_names(); }
    if folded || args.len() != 3 && args.len() != 4 {
        return None;
    }
    if args.len() == 4 && !matches!(literal_of(&args[3]), Some(Literal::Bool(false))) {
        return None;
    }
    proof! {
        assert forall|q: Asked| #[trigger] all_came(q, args@, given@) implies comes(q, args@[0])
            == itself(given@[0].value.means()) by {
            assert(came(q, args@[0], given@[0]));
        }
        assert(values_said(given@)[0] == itself(given@[0].value.means()));
    }
    let Literal::Text(text) = &given[0].value else {
        return None;
    };
    let (Some(left), Some(right)) = (side_of(&args[1]), side_of(&args[2])) else {
        return None;
    };
    Some(Literal::Text(text_between(text, &left, &right)))
}

verus! {

/// What `concat` and `string` give is the texts one after the other.
proof fn lemma_joined_gives(
    name: Text,
    folded: bool,
    args: Seq<Expr>,
    given: Seq<Came>,
    text: Option<String>,
    r: Option<Literal>,
)
    requires
        !folded,
        name == "concat"@ || name == "string"@ && args.len() == 1,
        args.len() == given.len(),
        match text {
            Some(text) => r matches Some(Literal::Text(t)) && t == text && text@ == joined(
                texts_said(given),
                Seq::empty(),
            ) && forall|i: int|
                0 <= i < given.len() ==> !((#[trigger] given[i]).value is Real) && text_of_value(
                    itself(given[i].value.means()),
                ) is Some,
            None => r is None && exists|i: int|
                0 <= i < given.len() && (#[trigger] given[i]).value is Real,
        },
    ensures
        gives(name, folded, args, given, r),
{
    hide(called);
    hide(joined);
    hide(text_of_value);
    hide(known_call);
    hide(came);
    lemma_text_names();
    assert forall|q: Asked|
        #![trigger known_call(q, name, folded, args)]
        all_came(q, args, given) implies ({
        let v = called(q, name, folded, args, values_said(given));
        match text {
            Some(text) => known_call(q, name, folded, args) && v == Value::Str(text@),
            None => !known_call(q, name, folded, args),
        }
    }) && (text matches Some(text) ==> kept(Value::Str(text@)) && written_of(Value::Str(text@))
        == Written::Text(text@)) by {
        if text is Some {
            lemma_joined_known(q, name, folded, args, given);
        } else {
            lemma_joined_double(q, name, folded, args, given);
        }
    }
    match r {
        Some(of) => {
            assert(text is Some);
            assert(of.means() == Written::Text((text->0)@));
            assert(itself(of.means()) == Value::Str((text->0)@));
            assert(name != "length"@);
            assert(of is Text);
        },
        None => {
            assert(text is None);
        },
    }
}

/// How Java writes a double is not known here.
proof fn lemma_joined_double(q: Asked, name: Text, folded: bool, args: Seq<Expr>, given: Seq<Came>)
    requires
        name == "concat"@ || name == "string"@,
        all_came(q, args, given),
        exists|i: int| 0 <= i < given.len() && (#[trigger] given[i]).value is Real,
    ensures
        !known_call(q, name, folded, args),
{
    hide(comes);
    lemma_text_names();
    let i = choose|i: int| 0 <= i < given.len() && (#[trigger] given[i]).value is Real;
    assert(came(q, args[i], given[i]));
    assert(comes(q, args[i]) is Real);
}

/// What `concat` and `string` of other values come to.
proof fn lemma_joined_known(q: Asked, name: Text, folded: bool, args: Seq<Expr>, given: Seq<Came>)
    requires
        !folded,
        name == "concat"@ || name == "string"@ && args.len() == 1,
        all_came(q, args, given),
        forall|i: int|
            0 <= i < given.len() ==> !((#[trigger] given[i]).value is Real) && text_of_value(
                itself(given[i].value.means()),
            ) is Some,
    ensures
        known_call(q, name, folded, args),
        called(q, name, folded, args, values_said(given)) == Value::Str(
            joined(texts_said(given), Seq::empty()),
        ),
{
    hide(text_of_value);
    hide(string_of);
    hide(joined);
    hide(all_texts);
    hide(called);
    hide(comes);
    hide(type_in);
    hide(may);
    hide(minus);
    lemma_text_names();
    let values = values_said(given);
    let texts = texts_said(given);
    let as_texts = strings_of(q, args, values);
    assert forall|i: int| 0 <= i < args.len() implies !(comes(q, #[trigger] args[i]) is Real) by {
        assert(came(q, args[i], given[i]));
        assert(!(given[i].value is Real));
    }
    assert forall|i: int| 0 <= i < args.len() implies writes(#[trigger] type_in(q, args[i])) by {
        assert(came(q, args[i], given[i]));
        assert(!(given[i].value is Real));
    }
    assert forall|i: int| 0 <= i < args.len() implies text_of_value(#[trigger] as_texts[i]) == Some(
        texts[i],
    ) && as_texts[i] == Value::Str(texts[i]) by {
        assert(came(q, args[i], given[i]));
        assert(!(given[i].value is Real));
        lemma_written_text(q, type_in(q, args[i]), values[i]);
    }
    lemma_all_have_texts(as_texts, texts);
    lemma_joined_texts(q, name, folded, args, values, texts);
}

/// What they give of arguments that each have a text.
proof fn lemma_joined_texts(
    q: Asked,
    name: Text,
    folded: bool,
    args: Seq<Expr>,
    values: Seq<Value>,
    texts: Seq<Text>,
)
    requires
        name == "concat"@ || name == "string"@ && args.len() == 1,
        args.len() == values.len() == texts.len(),
        forall|i: int| 0 <= i < args.len() ==> writes(#[trigger] type_in(q, args[i])),
        all_texts(strings_of(q, args, values)) == Some(texts),
        forall|i: int|
            0 <= i < args.len() ==> #[trigger] strings_of(q, args, values)[i] == Value::Str(
                texts[i],
            ),
    ensures
        called(q, name, folded, args, values) == Value::Str(joined(texts, Seq::empty())),
{
    hide(string_of);
    hide(all_texts);
    hide(substring_of);
    hide(between_of);
    hide(index_of);
    hide(java_calculated);
    hide(type_in);
    lemma_text_names();
    let one = strings_of(q, args, values);
    assert(args.len() == 1 ==> one[0] == Value::Str(texts[0]));
}

/// A value that is no double is written as its text.
proof fn lemma_written_text(q: Asked, ty: Ty, v: Value)
    requires
        ty == type_of_value(v),
        v is Int || v is Str || v is Bool,
        text_of_value(v) is Some,
    ensures
        string_of(q, ty, v) == Value::Str(text_of_value(v)->0),
        text_of_value(string_of(q, ty, v)) == text_of_value(v),
{
}

} // verus!

// What a query computes --------------------------------------------------------
verus! {

/// Whether this is what is known of an expression.
pub(super) open spec fn knows(of: Expr, r: Option<Came>) -> bool {
    match r {
        Some(c) => forall|q: Asked|
            #![trigger known_constant(q, of)]
            #![trigger came(q, of, c)]
            known_constant(q, of) && came(q, of, c),
        None => forall|q: Asked| !#[trigger] known_constant(q, of),
    }
}

/// The first operand of a run and the others.
spec fn run_of(of: Expr) -> (Expr, Seq<(Calc, Expr)>) {
    match of.says {
        Says::Math(first, rest) => (*first, rest@),
        _ => (of, Seq::empty()),
    }
}

/// The name a function is called by, and whether a `~` stands after it.
spec fn called_as(of: Expr) -> (Text, bool) {
    match of.says {
        Says::Call { name, folded, .. } => (name@, folded),
        _ => (Seq::empty(), false),
    }
}

/// A sign before what is known.
proof fn lemma_turned(q: Asked, of: Expr, minus_sign: bool, x: Expr)
    requires
        of.says matches Says::Signed { minus: m, of: y } && m == minus_sign && *y == x,
        literal_in(of) is None,
    ensures
        known_constant(q, of) == (known_constant(q, x) && is_numeric(comes(q, x)) && kept(
            comes(q, of),
        )),
        type_in(q, of) == type_in(q, x),
        comes(q, of) == if minus_sign {
            numbers(Op2::Multiply, comes(q, x), Value::Int(-1))
        } else {
            comes(q, x)
        },
        may(q, of) == if minus_sign {
            !is_whole(type_in(q, x))
        } else {
            may(q, x)
        },
        minus(q, of, Seq::empty()) == if !minus_sign {
            minus(q, x, Seq::empty())
        } else if may_be_signed(q, type_in(q, x)) {
            !minus(q, x, Seq::empty())
        } else {
            under_zero(q, comes(q, of))
        },
{
    hide(numbers);
    hide(under_zero);
    hide(kept);
    assert(parts_of(of) =~= seq![x]);
    assert(parts_of(of)[0] == x);
}

/// A run is known where its operands are and each step is.
proof fn lemma_run_known(q: Asked, of: Expr, first: Expr, rest: Seq<(Calc, Expr)>)
    requires
        of.says matches Says::Math(f, r) && *f == first && r@ == rest,
    ensures
        known_constant(q, of) == (known_constant(q, first) && (forall|j: int|
            0 <= j < rest.len() ==> known_constant(q, (#[trigger] rest[j]).1)) && known_run(
            q,
            first,
            rest,
        ) && kept(comes(q, of))),
{
    hide(kept);
    hide(comes);
    hide(known_run);
    let parts = parts_of(of);
    assert(parts[0] == first);
    assert forall|j: int| 0 <= j < rest.len() implies parts[j + 1] == (#[trigger] rest[j]).1 by {}
    if known_constant(q, of) {
        assert forall|j: int| 0 <= j < rest.len() implies known_constant(
            q,
            (#[trigger] rest[j]).1,
        ) by {
            assert(known_constant(q, parts[j + 1]));
        }
    }
    if known_constant(q, first) && (forall|j: int|
        0 <= j < rest.len() ==> known_constant(q, (#[trigger] rest[j]).1)) {
        assert forall|i: int| 0 <= i < parts.len() implies known_constant(
            q,
            #[trigger] parts[i],
        ) by {
            if i > 0 {
                assert(parts[i] == rest[i - 1].1);
            }
        }
    }
}

/// A run is not known where one of its steps is none.
proof fn lemma_run_refused(of: Expr, first: Expr, rest: Seq<(Calc, Expr)>, n: nat, a: Came, b: Came)
    requires
        of.says matches Says::Math(f, r) && *f == first && r@ == rest,
        !run_names(rest),
        n < rest.len(),
        is_number(a),
        forall|q: Asked| #[trigger] run_said(q, first, rest, n, a),
        knows(rest[n as int].1, Some(b)),
        !is_numeric(itself(b.value.means())) || (stands_after(rest[n as int].0, rest[n as int].1)
            ==> !kept(
            result_of(rest[n as int].0, itself(a.value.means()), itself(b.value.means())),
        )),
    ensures
        forall|q: Asked| !#[trigger] known_constant(q, of),
{
    hide(result_of);
    hide(stepped);
    hide(run_comes);
    hide(kept);
    let (op, next) = rest[n as int];
    assert forall|q: Asked| !#[trigger] known_constant(q, of) by {
        lemma_run_known(q, of, first, rest);
        assert(came(q, next, b));
        assert(run_said(q, first, rest, n, a));
        if known_constant(q, of) {
            assert(known_step(q, first, rest, n as int));
            lemma_run_steps(q, first, rest, n, a, b);
            lemma_stepped(q, op, a, b, next);
        }
    }
}

/// A run with an operand that is not known is not.
proof fn lemma_operand_unknown(of: Expr, first: Expr, rest: Seq<(Calc, Expr)>, i: int)
    requires
        of.says matches Says::Math(f, r) && *f == first && r@ == rest,
        0 <= i < rest.len(),
        knows(rest[i].1, None),
    ensures
        knows(of, None),
{
    hide(known_constant);
    assert forall|q: Asked| !#[trigger] known_constant(q, of) by {
        lemma_run_known(q, of, first, rest);
        assert(!known_constant(q, rest[i].1));
    }
}

/// Whether an expression is known whatever is asked.
spec fn always(of: Expr) -> bool {
    forall|q: Asked| #[trigger] known_constant(q, of)
}

/// A run whose every step is known is known.
proof fn lemma_run_is_known(
    of: Expr,
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    begins: Came,
    ends: Came,
)
    requires
        of.says matches Says::Math(f, r) && *f == first && r@ == rest,
        !names_a_field(of),
        !too_long(rest),
        knows(first, Some(begins)),
        is_number(begins),
        forall|j: int| 0 <= j < rest.len() ==> always((#[trigger] rest[j]).1),
        forall|q: Asked, j: int| 0 <= j < rest.len() ==> #[trigger] known_step(q, first, rest, j),
        forall|q: Asked| #[trigger] run_said(q, first, rest, rest.len(), ends),
    ensures
        knows(
            of,
            if kept(itself(ends.value.means())) {
                Some(ends)
            } else {
                None
            },
        ),
{
    hide(kept);
    hide(known_constant);
    hide(known_step);
    hide(run_said);
    assert forall|q: Asked|
        #![trigger known_constant(q, of)]
        #![trigger came(q, of, ends)]
        known_constant(q, of) == kept(itself(ends.value.means())) && came(q, of, ends) by {
        lemma_run_known(q, of, first, rest);
        assert(known_constant(q, first) && came(q, first, begins));
        assert forall|j: int| 0 <= j < rest.len() implies known_constant(
            q,
            (#[trigger] rest[j]).1,
        ) by {
            assert(always(rest[j].1));
        }
        assert(run_said(q, first, rest, rest.len(), ends));
        lemma_run_ends(q, of, first, rest, ends);
    }
}

/// And it goes on with what a step gives.
proof fn lemma_run_goes_on(first: Expr, rest: Seq<(Calc, Expr)>, n: nat, a: Came, b: Came, c: Came)
    requires
        !run_names(rest),
        n < rest.len(),
        is_number(a),
        is_number(b),
        forall|q: Asked| #[trigger] run_said(q, first, rest, n, a),
        knows(rest[n as int].1, Some(b)),
        took(rest[n as int].0, a, b, first_literal(first, n), rest[n as int].1, c),
    ensures
        is_number(c),
        forall|q: Asked| #[trigger] run_said(q, first, rest, n + 1, c),
        forall|q: Asked| #[trigger] known_step(q, first, rest, n as int),
{
    hide(result_of);
    hide(stepped);
    hide(step_minus);
    hide(run_comes);
    hide(run_signed);
    hide(run_carried);
    hide(kept);
    let (op, next) = rest[n as int];
    assert forall|q: Asked| #[trigger]
        run_said(q, first, rest, n + 1, c) && known_step(q, first, rest, n as int) by {
        assert(came(q, next, b));
        assert(run_said(q, first, rest, n, a));
        lemma_run_steps(q, first, rest, n, a, b);
        lemma_stepped(q, op, a, b, next);
        let v = run_comes(q, first, rest, n + 1);
        assert(step_minus(q, op, a, b, first_literal(first, n), next, v) == c.minus);
    }
    assert forall|q: Asked| #[trigger] known_step(q, first, rest, n as int) by {
        assert(run_said(q, first, rest, n + 1, c));
    }
}

/// What a run comes to is what its last operator gives.
proof fn lemma_run_ends(q: Asked, of: Expr, first: Expr, rest: Seq<(Calc, Expr)>, c: Came)
    requires
        of.says matches Says::Math(f, r) && *f == first && r@ == rest,
        !names_a_field(of),
        !too_long(rest),
        run_said(q, first, rest, rest.len(), c),
    ensures
        came(q, of, c),
{
    hide(says);
    hide(run_type);
    hide(run_minus);
    hide(run_may);
    let none = Seq::<Value>::empty();
    assert(rest.take(rest.len() as int) =~= rest);
    lemma_no_reads(first);
    assert(none.take(0) =~= none && none.skip(0) =~= none);
}

/// A call is known where its arguments are and what it gives of them is.
proof fn lemma_call_known(q: Asked, of: Expr, name: Text, folded: bool, args: Seq<Expr>)
    requires
        of.says matches Says::Call { name: n, folded: f, args: a } && n@ == name && f == folded
            && a@ == args,
    ensures
        known_constant(q, of) == ((forall|i: int|
            0 <= i < args.len() ==> known_constant(q, #[trigger] args[i])) && known_call(
            q,
            name,
            folded,
            args,
        ) && kept(comes(q, of))),
{
    hide(known_call);
    hide(kept);
    assert(parts_of(of) == args);
}

/// What a function of texts comes to is what it gives of what its arguments say.
proof fn lemma_text_call(
    q: Asked,
    of: Expr,
    name: Text,
    folded: bool,
    args: Seq<Expr>,
    given: Seq<Came>,
)
    requires
        of.says matches Says::Call { name: n, folded: f, args: a } && n@ == name && f == folded
            && a@ == args,
        !names_a_field(of),
        calc_of(name) is None,
        all_came(q, args, given),
    ensures
        comes(q, of) == called(q, name, folded, args, values_said(given)),
        !may(q, of),
        name == "length"@ ==> type_in(q, of) is Long,
        name == "concat"@ || name == "string"@ || name == "substring"@ || name == "between"@
            ==> type_in(q, of) is Text,
        minus(q, of, Seq::empty()) == under_zero(q, comes(q, of)),
{
    hide(called);
    hide(under_zero);
    hide(may);
    hide(minus);
    hide(type_in);
    let none = Seq::<Value>::empty();
    lemma_text_type(q, of, name, folded, args);
    let values = all_worked(q, args, none);
    assert forall|i: int| 0 <= i < args.len() implies values.len() == args.len()
        && #[trigger] values[i] == values_said(given)[i] by {
        lemma_all_alone(q, args, i);
        assert(came(q, args[i], given[i]));
    }
    if args.len() == 0 {
        assert(values =~= Seq::<Value>::empty());
    }
    assert(values =~= values_said(given));
}

/// What a function of arithmetic comes to is what its operator gives.
proof fn lemma_calculated_call(q: Asked, of: Expr, op: Calc, args: Seq<Expr>, a: Came, b: Came)
    requires
        of.says matches Says::Call { name, args: x, .. } && calc_of(name@) == Some(op) && x@
            == args,
        !names_a_field(of),
        args.len() == 2,
        came(q, args[0], a),
        came(q, args[1], b),
        is_numeric(itself(a.value.means())),
        is_numeric(itself(b.value.means())),
    ensures
        ({
            let v = comes(q, of);
            let ty = numeric(
                type_of_value(itself(a.value.means())),
                type_of_value(itself(b.value.means())),
            );
            let first = literal_in(args[0]);
            &&& v == stepped(q, op, a, b, args[1])
            &&& minus(q, of, Seq::empty()) == step_minus(q, op, a, b, first, args[1], v)
            &&& may(q, of) == may_after(op, a.may, b.may, first, literal_in(args[1]), ty)
            &&& type_in(q, of) == ty
        }),
{
    hide(combined);
    hide(minus_after);
    hide(may_write);
    hide(may);
    hide(minus);
    hide(worked);
    hide(type_in);
    let none = Seq::<Value>::empty();
    lemma_calculation_shape(q, of, op, args);
    lemma_calculation_value(q, of, op, args, none);
    lemma_calculation_sign(q, of, op, args, none);
    lemma_no_reads(args[0]);
    assert(none.take(0) =~= none && none.skip(0) =~= none);
}

} // verus!

/// A literal as what it comes to.
#[verus_spec(r =>
    requires
        literal_in(*node) == Some(of.means()),
        is_sound(of),
    ensures
        knows(*node, r),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the proof names the expression")
)]
fn from_literal(of: Literal, node: &Expr) -> Option<Came> {
    let (minus, may) = match &of {
        Literal::Null => return None,
        Literal::Int(n) => (*n < 0, false),
        Literal::Real(x, _) => {
            let bits = x.to_bits();
            (bits >= MINUS, bits == MINUS)
        }
        Literal::Text(_) | Literal::Bool(_) => (false, false),
    };
    let r = Came {
        value: of,
        minus,
        may,
    };
    proof! { lemma_known_literal(*node, r); }
    Some(r)
}

verus! {

/// A literal is written as Java writes it.
proof fn lemma_literal_written(of: Expr)
    ensures
        literal_in(of) matches Some(w) ==> w == written_of(itself(w)),
    decreases of,
{
    if let Says::Signed { of: x, .. } = of.says {
        lemma_literal_written(*x);
    }
}

/// What is said of a literal.
proof fn lemma_literal_comes(q: Asked, of: Expr)
    requires
        literal_in(of) is Some,
    ensures
        comes(q, of) == itself(literal_in(of)->0),
        may(q, of) == (comes(q, of) == Value::Real(0x8000_0000_0000_0000u64)),
        known_constant(q, of) == !(literal_in(of)->0 is Null),
{
    hide(literal_in);
    assert(literal_in(of)->0 is Null || literal_in(of)->0 is Int || literal_in(of)->0 is Real
        || literal_in(of)->0 is Text || literal_in(of)->0 is Bool);
}

/// And its sign.
proof fn lemma_literal_minus(q: Asked, of: Expr)
    requires
        literal_in(of) is Some,
    ensures
        minus(q, of, Seq::empty()) == match itself(literal_in(of)->0) {
            Value::Int(n) => n < 0,
            Value::Real(bits) => bits >= 0x8000_0000_0000_0000,
            v => under_zero(q, v),
        },
{
    hide(literal_in);
    hide(under_zero);
}

/// A literal comes to itself.
proof fn lemma_known_literal(of: Expr, r: Came)
    requires
        literal_in(of) == Some(r.value.means()),
        is_sound(r.value),
        !(r.value is Null),
        r.value matches Literal::Int(n) ==> r.minus == (n < 0) && !r.may,
        r.value matches Literal::Real(x, _) ==> r.minus == (x.to_bits_spec()
            >= 0x8000_0000_0000_0000u64) && r.may == (x.to_bits_spec() == 0x8000_0000_0000_0000u64),
        r.value is Text || r.value is Bool ==> !r.may,
    ensures
        knows(of, Some(r)),
{
    hide(under_zero);
    hide(comes);
    hide(may);
    hide(minus);
    hide(known_constant);
    hide(literal_in);
    hide(type_in);
    assert forall|q: Asked|
        #![trigger known_constant(q, of)]
        #![trigger came(q, of, r)]
        known_constant(q, of) && came(q, of, r) by {
        lemma_literal_node(q, of);
        lemma_literal_comes(q, of);
        lemma_literal_minus(q, of);
        lemma_literal_written(of);
    }
}

} // verus!

/// What the query computes comes to, where that is known here.
#[verus_spec(r =>
    requires
        !names_a_field(*node),
    ensures
        knows(*node, r),
    decreases node, 1nat,
)]
pub(super) fn known(node: &Expr) -> Option<Came> {
    if let Some(of) = literal_of(node) {
        return from_literal(of, node);
    }
    match &node.says {
        Says::Signed { minus, of } => {
            let x = known(of);
            turned(node, *minus, of, x)
        }
        Says::Math(..) => known_math(node),
        Says::Call { .. } => known_function(node),
        _ => None,
    }
}

/// What is known, with a sign before it.
#[verus_spec(r =>
    requires
        node.says matches Says::Signed { minus: m, of: y } && m == minus && *y == *of,
        literal_in(*node) is None,
        knows(*of, x),
    ensures
        knows(*node, r),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the proof names the expression")
)]
fn turned(node: &Expr, minus: bool, of: &Expr, x: Option<Came>) -> Option<Came> {
    proof! {
        assert forall|q: Asked| #[trigger] known_constant(q, *node) implies known_constant(q, *of)
            && is_numeric(comes(q, *of)) && kept(comes(q, *node)) by {
            lemma_turned(q, *node, minus, *of);
        }
    }
    let x = x?;
    proof! { assert(came(arbitrary(), *of, x)); }
    if !x.is_number() {
        proof! {
            assert forall|q: Asked| !#[trigger] known_constant(q, *node) by {
                assert(came(q, *of, x));
            }
        }
        return None;
    }
    let r = if minus { opposite(&x) } else { Some(x) };
    let r = match r {
        Some(r) if is_kept(&r.value) => r,
        _ => {
            proof! {
                assert forall|q: Asked| !#[trigger] known_constant(q, *node) by {
                    assert(came(q, *of, x));
                    lemma_turned(q, *node, minus, *of);
                }
            }
            return None;
        }
    };
    proof! {
        assert forall|q: Asked|
            #![trigger known_constant(q, *node)]
            #![trigger came(q, *node, r)]
            known_constant(q, *node) && came(q, *node, r) by {
            assert(came(q, *of, x));
            lemma_turned(q, *node, minus, *of);
        }
    }
    Some(r)
}

/// A number with the other sign.
#[verus_spec(r =>
    requires
        is_number(*x),
    ensures
        ({
            let v = itself(x.value.means());
            match r {
                Some(c) => {
                    let to = itself(c.value.means());
                    &&& to == numbers(Op2::Multiply, v, Value::Int(-1)) && is_numeric(to)
                    &&& type_of_value(to) == type_of_value(v) && is_sound(c.value)
                    &&& c.value.means() == written_of(to) && c.may == (v is Real)
                    &&& v is Real ==> c.minus == !x.minus
                    &&& v is Int ==> forall|q: Asked| #[trigger] under_zero(q, to) == c.minus
                },
                None => numbers(Op2::Multiply, v, Value::Int(-1)) is Missing,
            }
        }),
)]
fn opposite(x: &Came) -> Option<Came> {
    let one = Came {
        value: Literal::Int(-1),
        minus: true,
        may: false,
    };
    let value = calculated(Calc::Multiply, x, &one)?;
    let may = x.is_double();
    let minus = if may { !x.minus } else { is_under(&value) };
    Some(Came { value, minus, may })
}

/// What a run has come to one operator later.
#[verus_spec(r =>
    requires
        node.says matches Says::Math(f, all) && {
            &&& i < all@.len() && op == all@[i as int].0 && *next == all@[i as int].1
            &&& !run_names(all@) && literal_at(left) == first_literal(*f, i as nat)
            &&& forall|q: Asked| #[trigger] run_said(q, *f, all@, i as nat, *now)
        },
        is_number(*now),
        knows(*next, by),
    ensures
        match r {
            Some(c) => is_number(c) && always(*next) && (node.says matches Says::Math(f, all) && {
                &&& forall|q: Asked| #[trigger] run_said(q, *f, all@, (i + 1) as nat, c)
                &&& forall|q: Asked| #[trigger] known_step(q, *f, all@, i as int)
            }),
            None => knows(*node, None),
        },
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        unused_variables,
        reason = "the proof names the run and the place in it"
    )
)]
fn run_step(
    node: &Expr,
    op: Calc,
    now: &Came,
    by: Option<Came>,
    left: Option<&Literal>,
    next: &Expr,
    i: usize,
) -> Option<Came> {
    // What a step is and what is known are lemmas' to read.
    verus_exec_expr! { { hide(known_constant); hide(known_step); hide(took); hide(run_said); hide(result_of); hide(kept); } };
    proof_decl! { let ghost (one, others) = run_of(*node); }
    proof! {
        if by is None {
            lemma_operand_unknown(*node, one, others, i as int);
        }
    }
    let by = by?;
    proof! { assert(came(arbitrary(), *next, by)); }
    if !by.is_number() {
        proof! { lemma_run_refused(*node, one, others, i as nat, *now, by); }
        return None;
    }
    let to = step(op, now, &by, left, next);
    proof! {
        if to is None {
            lemma_run_refused(*node, one, others, i as nat, *now, by);
        }
    }
    let to = to?;
    proof! {
        lemma_run_goes_on(one, others, i as nat, *now, by, to);
        assert(always(*next)) by {
            assert(knows(*next, Some(by)));
        }
    }
    Some(to)
}

/// What a run comes to: each operator in turn, from the left.
#[verus_spec(r =>
    requires
        node.says is Math,
        !names_a_field(*node),
    ensures
        knows(*node, r),
    decreases node, 0nat,
)]
fn known_math(node: &Expr) -> Option<Came> {
    // What a step is and what is known are lemmas' to read.
    verus_exec_expr! { { hide(known_constant); hide(known_step); hide(run_said); } };
    let Says::Math(first, rest) = &node.says else {
        return None;
    };
    proof_decl! { let ghost (one, others) = (**first, rest@); }
    proof! {
        lemma_parts_smaller(*node);
        lemma_names(*node);
        assert(parts_of(*node)[0] == one);
        assert forall|q: Asked| #[trigger] known_constant(q, *node) implies known_constant(q, one)
            && known_run(q, one, others) && forall|j: int|
            0 <= j < others.len() ==> known_constant(q, (#[trigger] others[j]).1) by {
            lemma_run_known(q, *node, one, others);
        }
    }
    if rest.len() >= 32 {
        return None;
    }
    let mut now = known(first)?;
    proof! {
        assert(came(arbitrary(), one, now));
        assert forall|q: Asked| #[trigger] run_said(q, one, others, 0, now) by {
            assert(came(q, one, now));
            lemma_run_starts(q, one, others, now);
        }
    }
    if !now.is_number() {
        proof! {
            assert forall|q: Asked| !#[trigger] known_constant(q, *node) by {
                assert(known_constant(q, one) && came(q, one, now));
            }
        }
        return None;
    }
    proof_decl! { let ghost begins = now; }
    proof! {
        assert forall|j: int| 0 <= j < others.len() implies !names_a_field((#[trigger] others[j]).1) by {
            assert(parts_of(*node)[j + 1] == others[j].1);
        }
    }
    let own = literal_of(first);
    let mut left = own.as_ref();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            node.says matches Says::Math(f, r) && *f == one && r@ == others,
            rest@ == others,
            others.len() < 32,
            i <= others.len(),
            !run_names(others),
            forall|j: int| 0 <= j < others.len() ==> !names_a_field((#[trigger] others[j]).1),
            forall|j: int| 0 <= j < others.len() ==> #[trigger] parts_of(*node)[j + 1] == others[j].1,
            literal_at(left) == first_literal(one, i as nat),
            is_number(now),
            knows(one, Some(begins)),
            is_number(begins),
            forall|q: Asked, j: int| 0 <= j < i ==> #[trigger] known_step(q, one, others, j),
            forall|j: int| 0 <= j < i ==> always((#[trigger] others[j]).1),
            forall|q: Asked| #[trigger] run_said(q, one, others, i as nat, now),
        decreases others.len() - i,
    ))]
    while i < rest.len() {
        let (op, next) = &rest[i];
        proof! { lemma_parts_smaller(*node); }
        let by = known(next);
        let to = run_step(node, *op, &now, by, left, next, i)?;
        now = to;
        left = None;
        i += 1;
        proof! {
            assert forall|q: Asked| #[trigger] run_said(q, one, others, i as nat, now) by {
                assert(run_said(q, one, others, (i - 1 + 1) as nat, to));
            }
        }
    }
    proof! { lemma_run_is_known(*node, one, others, begins, now); }
    if !is_kept(&now.value) {
        return None;
    }
    Some(now)
}

/// What a function comes to.
#[verus_spec(r =>
    requires
        node.says is Call,
        !names_a_field(*node),
        literal_in(*node) is None,
    ensures
        knows(*node, r),
    decreases node, 0nat,
)]
fn known_function(node: &Expr) -> Option<Came> {
    let Says::Call { name, folded, args } = &node.says else {
        return None;
    };
    proof! {
        lemma_names(*node);
        lemma_parts_smaller(*node);
        assert(parts_of(*node) == args@);
        assert forall|q: Asked| #[trigger] known_constant(q, *node) implies forall|i: int|
            0 <= i < args@.len() ==> known_constant(q, #[trigger] args@[i]) by {
            lemma_call_known(q, *node, name@, *folded, args@);
        }
    }
    let mut given: Vec<Came> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            parts_of(*node) == args@,
            i <= args@.len(),
            given@.len() == i,
            forall|j: int| 0 <= j < args@.len() ==> !names_a_field(#[trigger] args@[j]),
            forall|q: Asked| #[trigger] known_constant(q, *node) ==> forall|j: int|
                0 <= j < args@.len() ==> known_constant(q, #[trigger] args@[j]),
            forall|j: int| 0 <= j < i ==> knows(#[trigger] args@[j], Some(given@[j])),
        decreases args@.len() - i,
    ))]
    while i < args.len() {
        proof! { lemma_parts_smaller(*node); }
        let one = known(&args[i])?;
        given.push(one);
        i += 1;
    }
    match calculation(name) {
        Some(op) => known_calculation(node, op, args, &given),
        None => known_text(node, name, *folded, args, &given),
    }
}

/// What a function of arithmetic comes to.
#[verus_spec(r =>
    requires
        node.says matches Says::Call { name, args: a, .. } && calc_of(name@) == Some(op) && a@
            == args@,
        !names_a_field(*node),
        given@.len() == args@.len(),
        forall|j: int| 0 <= j < args@.len() ==> knows(#[trigger] args@[j], Some(given@[j])),
    ensures
        knows(*node, r),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the proof names the call")
)]
fn known_calculation(node: &Expr, op: Calc, args: &[Expr], given: &[Came]) -> Option<Came> {
    // What the step says is a lemma's to read.
    verus_exec_expr! { { hide(took); hide(known_constant); hide(kept); hide(result_of); } };
    if args.len() != 2 {
        proof! { lemma_no_calculation(*node, op, args@, given@); }
        return None;
    }
    let (a, b) = (&given[0], &given[1]);
    proof! {
        assert(knows(args@[0], Some(*a)) && knows(args@[1], Some(*b)));
        assert(came(arbitrary(), args@[0], *a) && came(arbitrary(), args@[1], *b));
    }
    if !a.is_number() || !b.is_number() {
        proof! { lemma_no_calculation(*node, op, args@, given@); }
        return None;
    }
    let r = step(op, a, b, literal_of(&args[0]).as_ref(), &args[1]);
    proof! { lemma_known_calculation(*node, op, args@, given@, r); }
    r
}

/// What a function of texts comes to.
#[verus_spec(r =>
    requires
        node.says matches Says::Call { name: n, folded: f, args: a } && n@ == name@ && f == folded
            && a@ == args@,
        calc_of(name@) is None,
        !names_a_field(*node),
        given@.len() == args@.len(),
        forall|j: int| 0 <= j < args@.len() ==> knows(#[trigger] args@[j], Some(given@[j])),
    ensures
        knows(*node, r),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the proof names the call")
)]
fn known_text(
    node: &Expr,
    name: &str,
    folded: bool,
    args: &[Expr],
    given: &[Came],
) -> Option<Came> {
    // What a function gives is a lemma's to read.
    verus_exec_expr! { { hide(known_constant); hide(gives); hide(came); hide(kept); } };
    proof! {
        assert forall|j: int| 0 <= j < given@.len() implies !((#[trigger] given@[j]).value is Null) by {
            assert(knows(args@[j], Some(given@[j])));
            assert(came(arbitrary(), args@[j], given@[j]));
            reveal(came);
        }
    }
    let r = if name == "concat" || name == "string" {
        joined_call(name, folded, args, given)
    } else if name == "length" {
        length_call(folded, args, given)
    } else if name == "substring" {
        substring_call(folded, args, given)
    } else if name == "between" {
        between_call(folded, args, given)
    } else {
        proof! { lemma_no_text(*node, name@, folded, args@, given@); }
        return None;
    };
    proof! {
        if r is None {
            lemma_no_text(*node, name@, folded, args@, given@);
        }
    }
    let value = r?;
    let minus = match &value {
        Literal::Int(_) => is_under(&value),
        _ => false,
    };
    let r = Came {
        value,
        minus,
        may: false,
    };
    proof! { lemma_known_text(*node, name@, folded, args@, given@, r); }
    Some(r)
}

verus! {

/// Whether each of some is what is known of an argument.
spec fn all_known(args: Seq<Expr>, given: Seq<Came>) -> bool {
    &&& args.len() == given.len()
    &&& forall|j: int| 0 <= j < args.len() ==> knows(#[trigger] args[j], Some(given[j]))
}

/// A call whose arguments are known is known where what it gives of them is.
proof fn lemma_args_known(
    q: Asked,
    of: Expr,
    name: Text,
    folded: bool,
    args: Seq<Expr>,
    given: Seq<Came>,
)
    requires
        of.says matches Says::Call { name: n, folded: f, args: a } && n@ == name && f == folded
            && a@ == args,
        all_known(args, given),
    ensures
        all_came(q, args, given),
        known_constant(q, of) == (known_call(q, name, folded, args) && kept(comes(q, of))),
{
    hide(came);
    hide(known_call);
    hide(kept);
    hide(comes);
    hide(known_constant);
    lemma_call_known(q, of, name, folded, args);
    assert forall|j: int| 0 <= j < args.len() implies known_constant(q, #[trigger] args[j]) && came(
        q,
        args[j],
        given[j],
    ) by {
        assert(knows(args[j], Some(given[j])));
    }
}

/// What a function of texts comes to is known.
proof fn lemma_known_text(
    of: Expr,
    name: Text,
    folded: bool,
    args: Seq<Expr>,
    given: Seq<Came>,
    r: Came,
)
    requires
        of.says matches Says::Call { name: n, folded: f, args: a } && n@ == name && f == folded
            && a@ == args,
        !names_a_field(of),
        calc_of(name) is None,
        all_known(args, given),
        name == "concat"@ || name == "string"@ || name == "length"@ || name == "substring"@ || name
            == "between"@,
        gives(name, folded, args, given, Some(r.value)),
        !r.may,
        r.value is Int ==> forall|q: Asked| #[trigger]
            under_zero(q, itself(r.value.means())) == r.minus,
    ensures
        knows(of, Some(r)),
{
    hide(known_constant);
    hide(came);
    hide(gives);
    hide(under_zero);
    hide(names_a_field);
    assert forall|q: Asked|
        #![trigger known_constant(q, of)]
        #![trigger came(q, of, r)]
        known_constant(q, of) && came(q, of, r) by {
        assert(under_zero(q, itself(r.value.means())) == r.minus || !(r.value is Int));
        lemma_known_text_in(q, of, name, folded, args, given, r);
    }
}

/// The same of one place in the module.
proof fn lemma_known_text_in(
    q: Asked,
    of: Expr,
    name: Text,
    folded: bool,
    args: Seq<Expr>,
    given: Seq<Came>,
    r: Came,
)
    requires
        of.says matches Says::Call { name: n, folded: f, args: a } && n@ == name && f == folded
            && a@ == args,
        !names_a_field(of),
        calc_of(name) is None,
        all_known(args, given),
        name == "concat"@ || name == "string"@ || name == "length"@ || name == "substring"@ || name
            == "between"@,
        gives(name, folded, args, given, Some(r.value)),
        !r.may,
        r.value is Int ==> under_zero(q, itself(r.value.means())) == r.minus,
    ensures
        known_constant(q, of) && came(q, of, r),
{
    hide(called);
    hide(known_call);
    hide(known_constant);
    hide(under_zero);
    hide(comes);
    hide(type_in);
    hide(may);
    hide(minus);
    lemma_text_names();
    lemma_args_known(q, of, name, folded, args, given);
    lemma_text_call(q, of, name, folded, args, given);
    assert(known_call(q, name, folded, args));
}

/// What gives nothing that is known is not.
proof fn lemma_no_text(of: Expr, name: Text, folded: bool, args: Seq<Expr>, given: Seq<Came>)
    requires
        of.says matches Says::Call { name: n, folded: f, args: a } && n@ == name && f == folded
            && a@ == args,
        !names_a_field(of),
        calc_of(name) is None,
        all_known(args, given),
        gives(name, folded, args, given, None) || name != "concat"@ && name != "string"@ && name
            != "length"@ && name != "substring"@ && name != "between"@,
    ensures
        knows(of, None),
{
    hide(called);
    hide(known_constant);
    hide(comes);
    hide(kept);
    assert forall|q: Asked| !#[trigger] known_constant(q, of) by {
        lemma_args_known(q, of, name, folded, args, given);
        lemma_text_call(q, of, name, folded, args, given);
        assert(known_call(q, name, folded, args) ==> name == "concat"@ || name == "string"@ || name
            == "length"@ || name == "substring"@ || name == "between"@);
    }
}

/// Nor is a function of arithmetic of other than two numbers.
proof fn lemma_no_calculation(of: Expr, op: Calc, args: Seq<Expr>, given: Seq<Came>)
    requires
        of.says matches Says::Call { name, args: a, .. } && calc_of(name@) == Some(op) && a@
            == args,
        all_known(args, given),
        args.len() != 2 || !is_numeric(itself(given[0].value.means())) || !is_numeric(
            itself(given[1].value.means()),
        ),
    ensures
        knows(of, None),
{
    hide(known_constant);
    hide(comes);
    hide(kept);
    let (name, folded) = called_as(of);
    assert forall|q: Asked| !#[trigger] known_constant(q, of) by {
        lemma_args_known(q, of, name, folded, args, given);
        if args.len() == 2 {
            assert(came(q, args[0], given[0]) && came(q, args[1], given[1]));
        }
    }
}

/// What a function of arithmetic comes to is what the step of its operator gives.
proof fn lemma_known_calculation(
    of: Expr,
    op: Calc,
    args: Seq<Expr>,
    given: Seq<Came>,
    r: Option<Came>,
)
    requires
        of.says matches Says::Call { name, args: a, .. } && calc_of(name@) == Some(op) && a@
            == args,
        !names_a_field(of),
        args.len() == 2,
        all_known(args, given),
        is_number(given[0]),
        is_number(given[1]),
        match r {
            Some(c) => took(op, given[0], given[1], literal_in(args[0]), args[1], c),
            None => stands_after(op, args[1]) ==> !kept(
                result_of(op, itself(given[0].value.means()), itself(given[1].value.means())),
            ),
        },
    ensures
        knows(of, r),
{
    hide(known_constant);
    hide(took);
    hide(kept);
    hide(result_of);
    hide(came);
    let (name, folded) = called_as(of);
    assert forall|q: Asked|
        #![trigger known_constant(q, of)]
        match r {
            Some(c) => known_constant(q, of) && came(q, of, c),
            None => !known_constant(q, of),
        } by {
        lemma_args_known(q, of, name, folded, args, given);
        assert(came(q, args[0], given[0]) && came(q, args[1], given[1]));
        lemma_calculation_known(q, of, op, args, given[0], given[1], r);
    }
    if let Some(c) = r {
        assert forall|q: Asked| #[trigger] came(q, of, c) by {
            assert(known_constant(q, of));
        }
    }
}

/// The same of what is asked.
proof fn lemma_calculation_known(
    q: Asked,
    of: Expr,
    op: Calc,
    args: Seq<Expr>,
    a: Came,
    b: Came,
    r: Option<Came>,
)
    requires
        of.says matches Says::Call { name, args: x, .. } && calc_of(name@) == Some(op) && x@
            == args,
        !names_a_field(of),
        args.len() == 2,
        is_number(a),
        is_number(b),
        came(q, args[0], a),
        came(q, args[1], b),
        known_constant(q, of) == (known_call(q, called_as(of).0, called_as(of).1, args) && kept(
            comes(q, of),
        )),
        match r {
            Some(c) => took(op, a, b, literal_in(args[0]), args[1], c),
            None => stands_after(op, args[1]) ==> !kept(
                result_of(op, itself(a.value.means()), itself(b.value.means())),
            ),
        },
    ensures
        match r {
            Some(c) => known_constant(q, of) && came(q, of, c),
            None => !known_constant(q, of),
        },
{
    hide(result_of);
    hide(stepped);
    hide(step_minus);
    hide(kept);
    hide(may);
    hide(minus);
    hide(comes);
    hide(type_in);
    lemma_calculated_call(q, of, op, args, a, b);
    if stands_after(op, args[1]) {
        lemma_stepped(q, op, a, b, args[1]);
    }
    if let Some(c) = r {
        let v = itself(c.value.means());
        assert(step_minus(q, op, a, b, literal_in(args[0]), args[1], v) == c.minus);
    }
}

} // verus!

// The constant ------------------------------------------------------------------
verus! {

/// Whether a literal is what a constant comes to that the query computes.
pub(super) open spec fn is_constant(of: Literal, node: Expr) -> bool {
    let v = itself(of.means());
    &&& is_sound(of) && of != Literal::Int(i64::MIN) && of.means() == written_of(v)
    &&& of is Int || of is Real || of is Text
    &&& forall|q: Asked|
        #![trigger planned(q, node)]
        #![trigger known_constant(q, node)]
        planned(q, node) == v && known_constant(q, node) && type_in(q, node) == type_of_value(v)
}

/// Of what is known the script does not stop.
proof fn lemma_known_runs(q: Asked, of: Expr, place: bool)
    requires
        known_constant(q, of),
        !names_a_field(of),
    ensures
        !stops(q, of, Seq::empty(), place),
    decreases of, 1nat, 0nat,
{
    let none = Seq::<Value>::empty();
    lemma_parts_smaller(of);
    lemma_names(of);
    if literal_in(of) is None {
        match of.says {
            Says::Signed { of: x, .. } => {
                assert(parts_of(of)[0] == *x);
                lemma_known_runs(q, *x, place);
            },
            Says::Math(first, rest) => {
                lemma_run_known(q, of, *first, rest@);
                lemma_run_runs(q, of, *first, rest@, place);
            },
            Says::Call { name, args, .. } => {
                assert(parts_of(of) == args@);
                lemma_args_run(q, of, args@, place, places_from(name@, args@.len()));
            },
            _ => {},
        }
    }
}

/// Nor at a run of it.
proof fn lemma_run_runs(q: Asked, of: Expr, first: Expr, rest: Seq<(Calc, Expr)>, place: bool)
    requires
        of.says matches Says::Math(f, r) && *f == first && r@ == rest,
        !names_a_field(of),
        known_constant(q, first),
        forall|j: int| 0 <= j < rest.len() ==> known_constant(q, (#[trigger] rest[j]).1),
        known_run(q, first, rest),
    ensures
        !stops(q, of, Seq::empty(), place),
    decreases of, 0nat, rest.len() + 1,
{
    hide(known_constant);
    hide(kept);
    let none = Seq::<Value>::empty();
    lemma_parts_smaller(of);
    lemma_names(of);
    assert(parts_of(of)[0] == first);
    lemma_known_runs(q, first, place);
    assert forall|j: int| 0 <= j < rest.len() implies !names_a_field((#[trigger] rest[j]).1)
        && is_smaller_than(rest[j].1, of) by {
        assert(parts_of(of)[j + 1] == rest[j].1);
    }
    lemma_operands_run(q, of, rest, place);
    lemma_no_reads(first);
    assert(none.take(0) =~= none && none.skip(0) =~= none);
    assert forall|n: nat| 0 < n && named_after(rest.len(), n) implies !((#[trigger] run_made(
        q,
        worked(q, first, none),
        type_in(q, first),
        rest,
        worked_each(q, rest, none),
        n,
    )) is Missing) by {
        assert(known_step(q, first, rest, n - 1));
        assert(kept(run_comes(q, first, rest, n)));
        lemma_kept_there(run_comes(q, first, rest, n));
    }
}

/// A value that is kept is one.
proof fn lemma_kept_there(v: Value)
    requires
        kept(v),
    ensures
        !(v is Missing),
{
}

/// Nor at its operands.
proof fn lemma_operands_run(q: Asked, of: Expr, rest: Seq<(Calc, Expr)>, place: bool)
    requires
        forall|j: int|
            0 <= j < rest.len() ==> known_constant(q, (#[trigger] rest[j]).1) && !names_a_field(
                rest[j].1,
            ) && is_smaller_than(rest[j].1, of),
    ensures
        !some_operand_stops(q, rest, Seq::empty(), place),
    decreases of, 0nat, rest.len(),
{
    hide(known_constant);
    let none = Seq::<Value>::empty();
    if rest.len() > 0 {
        let before = rest.drop_last();
        assert forall|j: int| 0 <= j < before.len() implies known_constant(
            q,
            (#[trigger] before[j]).1,
        ) && !names_a_field(before[j].1) && is_smaller_than(before[j].1, of) by {
            assert(before[j] == rest[j]);
        }
        lemma_operands_run(q, of, before, place);
        assert(rest.last() == rest[rest.len() - 1]);
        lemma_known_runs(q, rest.last().1, place);
        lemma_no_run_names(before);
        lemma_no_run_reads(before);
        assert(none.take(0) =~= none && none.skip(0) =~= none);
    }
}

/// Operands that name no field.
proof fn lemma_no_run_names(rest: Seq<(Calc, Expr)>)
    requires
        forall|j: int| 0 <= j < rest.len() ==> !names_a_field((#[trigger] rest[j]).1),
    ensures
        !run_names(rest),
    decreases rest.len(),
{
    if rest.len() > 0 {
        let before = rest.drop_last();
        assert forall|j: int| 0 <= j < before.len() implies !names_a_field(
            (#[trigger] before[j]).1,
        ) by {
            assert(before[j] == rest[j]);
        }
        lemma_no_run_names(before);
        assert(rest.last() == rest[rest.len() - 1]);
    }
}

/// Nor at the arguments of a call.
proof fn lemma_args_run(q: Asked, of: Expr, args: Seq<Expr>, place: bool, from: nat)
    requires
        forall|j: int|
            0 <= j < args.len() ==> known_constant(q, #[trigger] args[j]) && !names_a_field(args[j])
                && is_smaller_than(args[j], of),
    ensures
        !some_argument_stops(q, args, Seq::empty(), place, from),
    decreases of, 0nat, args.len(),
{
    hide(known_constant);
    let none = Seq::<Value>::empty();
    if args.len() > 0 {
        let before = args.drop_last();
        assert forall|j: int| 0 <= j < before.len() implies known_constant(q, #[trigger] before[j])
            && !names_a_field(before[j]) && is_smaller_than(before[j], of) by {
            assert(before[j] == args[j]);
        }
        lemma_args_run(q, of, before, place, from);
        assert(args.last() == args[args.len() - 1]);
        if place || args.len() - 1 >= from {
            lemma_known_runs(q, args.last(), true);
        } else {
            lemma_known_runs(q, args.last(), false);
        }
        lemma_no_some_names(before);
        lemma_no_all_reads(before);
        assert(none.take(0) =~= none && none.skip(0) =~= none);
    }
}

/// Arguments that name no field.
proof fn lemma_no_some_names(args: Seq<Expr>)
    requires
        forall|j: int| 0 <= j < args.len() ==> !names_a_field(#[trigger] args[j]),
    ensures
        !some_names(args),
    decreases args.len(),
{
    if args.len() > 0 {
        let before = args.drop_last();
        assert forall|j: int| 0 <= j < before.len() implies !names_a_field(
            #[trigger] before[j],
        ) by {
            assert(before[j] == args[j]);
        }
        lemma_no_some_names(before);
        assert(args.last() == args[args.len() - 1]);
    }
}

/// What the planner has of what names no field and does not stop.
proof fn lemma_planned_alone(q: Asked, of: Expr)
    requires
        literal_in(of) is None,
        !names_a_field(of),
        !planned_null(of),
        !stops(q, of, Seq::empty(), false),
    ensures
        planned(q, of) == if there(computed(q, of, Seq::empty())) {
            computed(q, of, Seq::empty())
        } else {
            Value::Missing
        },
{
    hide(computed);
    hide(stops);
    hide(there);
    let none = Seq::new(reads(of).len(), |i: int| Value::Missing);
    lemma_no_reads(of);
    assert(none =~= Seq::<Value>::empty());
    lemma_null_written(of);
}

/// What is known is what the planner has, with the sign that Java gives a zero.
proof fn lemma_known_planned(q: Asked, of: Expr, c: Came)
    requires
        literal_in(of) is None,
        !names_a_field(of),
        !planned_null(of),
        known_constant(q, of),
        came(q, of, c),
    ensures
        planned(q, of) == with_zero(itself(c.value.means()), c.may && c.minus),
{
    hide(known_constant);
    hide(worked);
    hide(computed);
    hide(planned);
    hide(may);
    hide(minus);
    hide(with_zero);
    hide(type_in);
    hide(planned_null);
    lemma_known_runs(q, of, false);
    lemma_computed_signed(q, of, Seq::empty());
    lemma_planned_alone(q, of);
    let v = itself(c.value.means());
    lemma_signed_there(v, c.may && c.minus);
    if c.may {
        assert(is_numeric(v));
    }
}

/// A sign makes no value of none.
proof fn lemma_signed_there(v: Value, minus: bool)
    requires
        is_numeric(v) || v is Str || v is Bool,
    ensures
        with_zero(v, minus) == if v == Value::Real(0u64) || v == Value::Real(
            0x8000_0000_0000_0000u64,
        ) || v == Value::Int(0) && minus {
            Value::Real(
                if minus {
                    0x8000_0000_0000_0000u64
                } else {
                    0u64
                },
            )
        } else {
            v
        },
        there(with_zero(v, minus)),
{
}

/// The type of a function of texts, and that it carries no sign.
proof fn lemma_text_type(q: Asked, of: Expr, name: Text, folded: bool, args: Seq<Expr>)
    requires
        of.says matches Says::Call { name: n, folded: f, args: a } && n@ == name && f == folded
            && a@ == args,
        calc_of(name) is None,
    ensures
        !may(q, of),
        name == "length"@ ==> type_in(q, of) is Long,
        name == "concat"@ || name == "string"@ || name == "substring"@ || name == "between"@
            ==> type_in(q, of) is Text,
        minus(q, of, Seq::empty()) == under_zero(q, comes(q, of)),
{
    hide(called);
    hide(under_zero);
    lemma_text_names();
}

/// What is known of a constant that the query computes is the literal it comes to.
proof fn lemma_is_constant(of: Expr, c: Came, to: Literal)
    requires
        literal_in(of) is None,
        !names_a_field(of),
        !planned_null(of),
        knows(of, Some(c)),
        is_sound(to),
        to.means() == written_of(itself(to.means())),
        itself(to.means()) == with_zero(itself(c.value.means()), c.may && c.minus),
    ensures
        is_constant(to, of),
{
    hide(known_constant);
    hide(planned);
    hide(comes);
    hide(type_in);
    hide(may);
    hide(minus);
    hide(names_a_field);
    hide(planned_null);
    hide(with_zero);
    let v = itself(c.value.means());
    assert(came(arbitrary(), of, c));
    lemma_signed_there(v, c.may && c.minus);
    assert forall|q: Asked|
        #![trigger planned(q, of)]
        #![trigger known_constant(q, of)]
        planned(q, of) == itself(to.means()) && known_constant(q, of) && type_in(q, of)
            == type_of_value(itself(to.means())) by {
        assert(known_constant(q, of) && came(q, of, c));
        lemma_known_planned(q, of, c);
    }
    lemma_known_kept(arbitrary(), of);
}

/// What is computed is a number or a text.
proof fn lemma_known_kept(q: Asked, of: Expr)
    requires
        known_constant(q, of),
        literal_in(of) is None,
    ensures
        kept(comes(q, of)),
{
    hide(comes);
    hide(kept);
}

/// What is planned as `null` writes it.
proof fn lemma_planned_writes(of: Expr)
    ensures
        planned_null(of) ==> crate::eql::meaning::conditions::has_null(of),
    decreases of,
{
    lemma_parts_smaller(of);
    if planned_null(of) && !(of.says is Null) {
        let i = choose|i: int|
            0 <= i < parts_of(of).len() && planned_null(#[trigger] parts_of(of)[i]);
        lemma_planned_writes(parts_of(of)[i]);
    }
}

} // verus!

/// Whether a side is a constant that the query computes and that is not known here.
#[verus_spec(r => ensures forall|q: Asked| r == #[trigger] unknown_side(q, *node))]
pub(super) fn is_unknown_side(node: &Expr) -> bool {
    if literal_of(node).is_some() || reads_a_field(node) || has_null(node) {
        return false;
    }
    proof! { lemma_planned_writes(*node); }
    let r = constant_of(node).is_none();
    proof! {
        if !r {
            assert forall|q: Asked| !#[trigger] unknown_side(q, *node) by {
                assert(known_constant(q, *node));
            }
        }
    }
    r
}

/// The literal that a constant comes to, where that is known here.
#[verus_spec(r =>
    requires
        !names_a_field(*node),
        !planned_null(*node),
        literal_in(*node) is None,
    ensures
        match r {
            Some(of) => is_constant(of, *node),
            None => forall|q: Asked| !#[trigger] known_constant(q, *node),
        },
)]
pub(super) fn constant_of(node: &Expr) -> Option<Literal> {
    let of = known(node)?;
    proof_decl! { let ghost found = of; }
    proof! {
        assert(came(arbitrary(), *node, found));
        lemma_signed_there(itself(found.value.means()), found.may && found.minus);
    }
    let minus = of.may && of.minus;
    let value = if matches!(of.value, Literal::Real(..)) && of.value.is_zero() {
        zero(minus)
    } else {
        of.value
    };
    proof! { lemma_is_constant(*node, found, value); }
    Some(value)
}

/// 0.0, or -0.0.
#[verus_spec(r =>
    ensures
        r is Real && is_sound(r) && r.means() == written_of(itself(r.means())),
        itself(r.means()) == Value::Real(if minus { 0x8000_0000_0000_0000u64 } else { 0u64 }),
)]
fn zero(minus: bool) -> Literal {
    let x = double(if minus { MINUS } else { 0 });
    proof! {
        assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
        assert(is_finite(MINUS) && is_finite(0));
        lemma_finite(x);
    }
    real_of(x)
}
