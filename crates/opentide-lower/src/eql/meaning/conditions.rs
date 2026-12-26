//! Whether an EQL condition holds for an event: the profile's "missing", "lists"
//! and "conversion", and its rows of the operators, over
//! `opentide_eql::reading`'s plain tree.
//!
//! "A condition that reads only optional fields that no index has" is known when
//! the query is planned, and Elasticsearch settles it then: it may have no
//! answer (None). What it settles is also why some conditions that hold for an
//! event read differently under `not`, `or` and `== true`.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::values::{
    are_picks, computed, index_finds, index_holds, is_field, literal_in, matches_all,
    names_a_field, one_text_in, reads, script_finds, script_holds, type_in,
};
#[cfg(verus_keep_ghost)]
use super::{Asked, asked, is_mapped, open_name, unread, value_of};
#[cfg(verus_keep_ghost)]
use crate::esql::value::Ty;
#[cfg(verus_keep_ghost)]
use crate::index::Order;
#[cfg(verus_keep_ghost)]
use crate::indexed::{Written, beside, compared, is_literal, is_ranged, itself, sign_of};
#[cfg(verus_keep_ghost)]
use crate::told::{second, there};
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{Calc, Expr, How, Says, Sign};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Op;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic, divide, nearest, real_value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Quotient;
use vstd::prelude::*;

verus! {

// The shape of a tree.
/// Whether an expression, or a part of it, is so.
pub open spec fn anywhere(of: Expr, is: spec_fn(Expr) -> bool) -> bool
    decreases of,
{
    is(of) || match of.says {
        Says::And(parts) => exists|i: int|
            0 <= i < parts@.len() && anywhere(#[trigger] parts@[i], is),
        Says::Or(parts) => exists|i: int|
            0 <= i < parts@.len() && anywhere(#[trigger] parts@[i], is),
        Says::Not(a) => anywhere(*a, is),
        Says::Compare(l, _, r) => anywhere(*l, is) || anywhere(*r, is),
        Says::Among { of: left, values, .. } => anywhere(*left, is) || exists|i: int|
            0 <= i < values@.len() && anywhere(#[trigger] values@[i], is),
        Says::Signed { of: a, .. } => anywhere(*a, is),
        Says::Math(first, ops) => anywhere(*first, is) || exists|i: int|
            0 <= i < ops@.len() && anywhere((#[trigger] ops@[i]).1, is),
        Says::Call { args, .. } => exists|i: int|
            0 <= i < args@.len() && anywhere(#[trigger] args@[i], is),
        _ => false,
    }
}

/// A function that is a condition.
pub open spec fn is_predicate(name: Text) -> bool {
    name == "startsWith"@ || name == "endsWith"@ || name == "stringContains"@ || name
        == "cidrMatch"@
}

/// A function that is arithmetic: Elasticsearch reads it as its operator.
pub open spec fn is_arithmetic(name: Text) -> bool {
    name == "add"@ || name == "subtract"@ || name == "multiply"@ || name == "divide"@ || name
        == "modulo"@
}

/// Whether it is a condition, which another side may be compared with.
pub open spec fn is_condition(of: Expr) -> bool {
    match of.says {
        Says::And(_) | Says::Or(_) | Says::Not(_) | Says::Compare(..) | Says::Among { .. } => true,
        Says::Call { name, .. } => is_predicate(name@),
        _ => false,
    }
}

/// Whether it reads a field that has a value or a mapping: any field that is not
/// optional, and an optional one that an index has.
pub open spec fn mapped_in(q: Asked, of: Expr) -> bool {
    anywhere(
        of,
        |x: Expr|
            match x.says {
                Says::Field { name, optional } => !optional || is_mapped(q, name@),
                Says::Unnamed(_) => true,
                _ => false,
            },
    )
}

/// Whether it names an optional field that no index has.
pub open spec fn unmapped_in(q: Asked, of: Expr) -> bool {
    anywhere(
        of,
        |x: Expr|
            x.says matches Says::Field { name, optional } && optional && !is_mapped(q, name@),
    )
}

/// Whether the query writes `null` in it.
pub open spec fn has_null(of: Expr) -> bool {
    anywhere(of, |x: Expr| x.says is Null)
}

/// Whether it has a `null` inside a function other than arithmetic.
pub open spec fn null_in_function(of: Expr) -> bool {
    anywhere(
        of,
        |x: Expr|
            x.says matches Says::Call { name, args, .. } && !is_arithmetic(name@) && exists|i: int|
                0 <= i < args@.len() && has_null(#[trigger] args@[i]),
    )
}

/// Whether it is a run of arithmetic, or a function that is one.
pub open spec fn is_run(of: Expr) -> bool {
    match of.says {
        Says::Math(..) => true,
        Says::Call { name, .. } => is_arithmetic(name@),
        _ => false,
    }
}

/// Whether it has a run of arithmetic with a `null` in it.
pub open spec fn run_with_null(of: Expr) -> bool {
    anywhere(of, |x: Expr| is_run(x) && has_null(x))
}

/// Whether it has a run of arithmetic with "an optional field beside another
/// field, where no index has the optional one".
pub open spec fn optional_beside(q: Asked, of: Expr) -> bool {
    anywhere(of, |x: Expr| is_run(x) && unmapped_in(q, x) && mapped_in(q, x))
}

/// Whether it is nothing but a remainder.
pub open spec fn is_remainder(of: Expr) -> bool {
    match of.says {
        Says::Math(_, ops) => forall|i: int|
            0 <= i < ops@.len() ==> (#[trigger] ops@[i]).0 is Modulo,
        Says::Call { name, .. } => name@ == "modulo"@,
        _ => false,
    }
}

/// What Elasticsearch asks in its place: without a `+` before it, and without
/// `string()` of a text field.
pub open spec fn bare(q: Asked, of: Expr) -> Expr
    decreases of,
{
    match of.says {
        Says::Signed { minus, of: a } => if minus {
            of
        } else {
            bare(q, *a)
        },
        Says::Call { name, args, .. } => if name@ == "string"@ && args@.len() == 1 && type_in(
            q,
            args@[0],
        ) is Text {
            bare(q, args@[0])
        } else {
            of
        },
        _ => of,
    }
}

// Values.
/// The fields a script reads for some expressions, one after another.
pub open spec fn reads_all(of: Seq<Expr>) -> Seq<(Text, bool)>
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        reads(of[0]) + reads_all(of.drop_first())
    }
}

/// What a script computes for each of them, from the picks of all.
pub open spec fn each(q: Asked, of: Seq<Expr>, picks: Seq<Value>) -> Seq<Value>
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        let n = reads(of[0]).len() as int;
        seq![computed(q, of[0], picks.take(n))] + each(q, of.drop_first(), picks.skip(n))
    }
}

/// The value of an expression that reads no field that is mapped: `null` where
/// it names a field, for "a function of a missing value gives null".
pub open spec fn constant(q: Asked, of: Expr) -> Value {
    if of.says is Null || names_a_field(of) {
        Value::Missing
    } else {
        match literal_in(of) {
            Some(w) => itself(w),
            None => computed(q, of, Seq::empty()),
        }
    }
}

/// How a double is written: a format.
pub uninterp spec fn written_real(bits: u64) -> Text;

/// The literal that a computed constant is.
pub open spec fn written_of(v: Value) -> Written {
    match v {
        Value::Str(text) => Written::Text(text),
        Value::Int(n) => Written::Int(n),
        Value::Real(bits) => Written::Real(bits, written_real(bits)),
        Value::Bool(is) => Written::Bool(is),
        _ => Written::Null,
    }
}

/// The place of a double in Java's order, in which -0.0 is before 0.0.
pub open spec fn place_of(bits: u64) -> int {
    if bits >= 0x8000_0000_0000_0000u64 {
        -(bits - 0x8000_0000_0000_0000u64) - 1
    } else {
        bits as int
    }
}

/// The place of a number beside a double: a whole number as the nearest one.
pub open spec fn as_double(v: Value) -> int {
    match v {
        Value::Real(bits) => place_of(bits),
        Value::Int(n) => match nearest(n, 1) {
            Some(bits) => place_of(bits),
            None => n,
        },
        _ => 0,
    }
}

/// Whether a value is a number.
pub open spec fn is_numeric(v: Value) -> bool {
    v is Int || v is Real
}

/// The sign of a comparison.
pub open spec fn text_of_sign(sign: Sign) -> Text {
    match sign {
        Sign::Eq => "=="@,
        Sign::Ne => "!="@,
        Sign::Lt => sign_of(Order::Lt),
        Sign::Le => sign_of(Order::Le),
        Sign::Gt => sign_of(Order::Gt),
        Sign::Ge => sign_of(Order::Ge),
    }
}

/// The order a sign asks; `Lt` for `==` and `!=`, which ask none.
pub open spec fn order_of(sign: Sign) -> Order {
    match sign {
        Sign::Le => Order::Le,
        Sign::Gt => Order::Gt,
        Sign::Ge => Order::Ge,
        _ => Order::Lt,
    }
}

/// Whether it is `<`, `<=`, `>` or `>=`.
pub open spec fn is_order(sign: Sign) -> bool {
    !(sign is Eq) && !(sign is Ne)
}

/// The sign with the sides changed: "`5 < n` is `n > 5`".
pub open spec fn mirrored(sign: Sign) -> Sign {
    match sign {
        Sign::Lt => Sign::Gt,
        Sign::Le => Sign::Ge,
        Sign::Gt => Sign::Lt,
        Sign::Ge => Sign::Le,
        _ => sign,
    }
}

/// Whether two places stand as an order says.
pub open spec fn places(order: Order, a: int, b: int) -> bool {
    match order {
        Order::Lt => a < b,
        Order::Le => a <= b,
        Order::Gt => a > b,
        Order::Ge => a >= b,
    }
}

/// Whether two values that a script has are equal. A computed value is compared
/// with a literal "as it is written": a text is never a number. Two whole numbers
/// are compared as such and any other two numbers as doubles.
pub open spec fn same(q: Asked, a: Value, b: Value) -> bool {
    if a is Int && b is Int {
        a == b
    } else if is_numeric(a) && is_numeric(b) {
        as_double(a) == as_double(b)
    } else if (a is Str && b is Str) || (a is Bool && b is Bool) || (a is Time && b is Time) {
        a == b
    } else {
        false
    }
}

/// The same of an order; `false` comes before `true`.
pub open spec fn ordered(q: Asked, sign: Sign, a: Value, b: Value) -> bool {
    let order = order_of(sign);
    match (a, b) {
        (Value::Int(x), Value::Int(y)) => places(order, x, y),
        (Value::Bool(x), Value::Bool(y)) => places(
            order,
            if x {
                1int
            } else {
                0int
            },
            if y {
                1int
            } else {
                0int
            },
        ),
        _ => if is_numeric(a) && is_numeric(b) {
            places(order, as_double(a), as_double(b))
        } else if (a is Str && b is Str) || (a is Time && b is Time) {
            compared(
                q.env,
                q.own,
                match order {
                    Order::Lt => Op::Lt,
                    Order::Le => Op::Le,
                    Order::Gt => Op::Gt,
                    Order::Ge => Op::Ge,
                },
                a,
                b,
            )
        } else {
            false
        },
    }
}

// A side beside a literal.
/// "What reads a field alone beside a literal" is asked of the index: "some value
/// of the field" meets it, and `!=` when none is equal.
pub open spec fn of_index(q: Asked, name: Text, ty: Ty, sign: Sign, literal: Written) -> bool {
    let v = value_of(q, name);
    let of = beside(literal, ty);
    match sign {
        Sign::Eq => is_literal(q.env, q.own, v, ty, itself(literal), of),
        Sign::Ne => !is_literal(q.env, q.own, v, ty, itself(literal), of),
        _ => is_ranged(
            q.env,
            q.own,
            Value::Time(q.now),
            v,
            ty,
            order_of(sign),
            itself(literal),
            of,
            second(q.env, open_name("version"@)),
        ),
    }
}

/// Whether some value a script computes is as a sign says beside a value.
pub open spec fn some_computed(q: Asked, side: Expr, sign: Sign, v: Value) -> bool {
    exists|picks: Seq<Value>| #[trigger]
        are_picks(q, reads(side), picks) && {
            let x = computed(q, side, picks);
            &&& !(x is Missing)
            &&& if is_order(sign) {
                ordered(q, sign, x, v)
            } else {
                same(q, x, v)
            }
        }
}

/// A side beside a literal that is not `null`: of the index where it is a field,
/// and else of a script, where "`!=`" is true of a value that is missing.
pub open spec fn plain(q: Asked, side: Expr, sign: Sign, literal: Written, v: Value) -> bool {
    let of = bare(q, side);
    match of.says {
        Says::Field { name, .. } => of_index(q, name@, type_in(q, of), sign, literal),
        _ => match sign {
            Sign::Ne => !some_computed(q, side, Sign::Eq, v),
            _ => some_computed(q, side, sign, v),
        },
    }
}

/// "`== null` asks whether there is no value": of what a script computes, whether
/// some combination gives none, or there is no combination.
pub open spec fn absent(q: Asked, side: Expr) -> bool {
    let of = bare(q, side);
    match of.says {
        Says::Field { name, .. } => !there(value_of(q, name@)),
        _ => {
            ||| !exists|picks: Seq<Value>| #[trigger] are_picks(q, reads(side), picks)
            ||| exists|picks: Seq<Value>| #[trigger]
                are_picks(q, reads(side), picks) && computed(q, side, picks) is Missing
        },
    }
}

// An order with `null`.
/// What an order beside `null` is of a side.
pub ghost enum Nulled {
    /// Whether this field has a value.
    Asks(Text),
    /// Elasticsearch fails the query, or the type of a field decides: a box.
    Fails,
    /// What is computed is compared with `null`, which is false.
    Stays,
}

/// Whether a type is one of whole numbers. "Where a type is not known" the open
/// `whole_numbers` says.
pub open spec fn whole(q: Asked, of: Expr) -> bool {
    match type_in(q, of) {
        Ty::Int | Ty::Long => true,
        Ty::Unknown => !second(q.env, open_name("whole_numbers"@)),
        _ => false,
    }
}

/// Whether Elasticsearch moves a factor or divisor without a field to `null`:
/// one that is a whole number and not 0.
pub open spec fn moves_factor(q: Asked, of: Expr) -> bool {
    constant(q, of) matches Value::Int(k) && k != 0
}

/// "`x < null` and its like ask of a field whether it has a value, also of one
/// that whole numbers are added to or taken from or that a sign stands before,
/// and are false of what else is computed."
pub open spec fn nulled(q: Asked, of: Expr) -> Nulled
    decreases of, 1nat, 0nat,
{
    match of.says {
        Says::Field { name, .. } => Nulled::Asks(name@),
        Says::Unnamed(_) => Nulled::Fails,
        Says::Signed { of: a, .. } => nulled(q, *a),
        Says::Math(_, ops) => nulled_run(q, of, ops@.len()),
        Says::Call { name, args, .. } => if name@ == "string"@ && args@.len() == 1 {
            match type_in(q, args@[0]) {
                Ty::Text => nulled(q, args@[0]),
                Ty::Unknown => Nulled::Fails,
                _ => Nulled::Stays,
            }
        } else if args@.len() == 2 && (name@ == "add"@ || name@ == "subtract"@) {
            if !(whole(q, args@[0]) && whole(q, args@[1])) {
                Nulled::Stays
            } else if names_a_field(args@[0]) && !names_a_field(args@[1]) {
                nulled(q, args@[0])
            } else if !names_a_field(args@[0]) && names_a_field(args@[1]) {
                nulled(q, args@[1])
            } else {
                Nulled::Stays
            }
        } else if args@.len() == 2 && (name@ == "multiply"@ || name@ == "divide"@) {
            let left = names_a_field(args@[0]);
            let right = names_a_field(args@[1]);
            if left != right && !(name@ == "divide"@ && whole(q, args@[0]) && whole(q, args@[1]))
                && moves_factor(
                q,
                if left {
                    args@[1]
                } else {
                    args@[0]
                },
            ) {
                Nulled::Fails
            } else {
                Nulled::Stays
            }
        } else {
            Nulled::Stays
        },
        _ => Nulled::Stays,
    }
}

/// The same of the first `n` operators of a run, with the operand before them.
pub open spec fn nulled_run(q: Asked, of: Expr, n: nat) -> Nulled
    decreases of, 0nat, n,
{
    match of.says {
        Says::Math(first, ops) => if n == 0 || n > ops@.len() {
            nulled(q, *first)
        } else {
            let op = ops@[n - 1].0;
            let e = ops@[n - 1].1;
            let before = names_a_field(*first) || exists|i: int|
                0 <= i < n - 1 && names_a_field((#[trigger] ops@[i]).1);
            let after = names_a_field(e);
            let whole_before = whole(q, *first) && forall|i: int|
                0 <= i < n - 1 ==> whole(q, (#[trigger] ops@[i]).1);
            if before == after || op is Modulo {
                Nulled::Stays
            } else if op is Add || op is Subtract {
                if !(whole_before && whole(q, e)) {
                    Nulled::Stays
                } else if before {
                    nulled_run(q, of, (n - 1) as nat)
                } else {
                    nulled(q, e)
                }
            } else if op is Divide && whole_before && whole(q, e) {
                Nulled::Stays
            } else if before {
                if moves_factor(q, e) {
                    Nulled::Fails
                } else {
                    Nulled::Stays
                }
            } else if n > 1 || moves_factor(q, *first) {
                Nulled::Fails
            } else {
                Nulled::Stays
            }
        },
        _ => Nulled::Stays,
    }
}

// A `double` times or divided by a whole number.
/// Whether it is, under its signs, a product or quotient of doubles, which
/// Elasticsearch may solve for what is multiplied.
pub open spec fn is_product(q: Asked, of: Expr) -> bool
    decreases of,
{
    match of.says {
        Says::Signed { of: a, .. } => is_product(q, *a),
        Says::Math(first, ops) => ops@.len() > 0 && (ops@.last().0 is Multiply
            || ops@.last().0 is Divide) && !(whole(q, *first) && forall|i: int|
            0 <= i < ops@.len() ==> whole(q, (#[trigger] ops@[i]).1)),
        Says::Call { name, args, .. } => args@.len() == 2 && (name@ == "multiply"@ || name@
            == "divide"@) && !(whole(q, args@[0]) && whole(q, args@[1])),
        _ => false,
    }
}

/// A number with the other sign.
pub open spec fn negated(v: Value) -> Value {
    match v {
        Value::Int(n) => Value::Int(-n),
        Value::Real(bits) => Value::Real(bits ^ 0x8000_0000_0000_0000u64),
        _ => v,
    }
}

/// What the other side becomes when a factor `k` moves to it: divided by it,
/// and multiplied by a divisor, as doubles.
pub open spec fn solved(divisor: bool, v: Value, k: int) -> Value {
    let x = match v {
        Value::Int(n) => real_value(n, 1),
        _ => v,
    };
    if divisor {
        arithmetic(Operation::Multiply, x, Value::Int(k))
    } else {
        divide(x, Value::Int(k), Quotient::Real)
    }
}

/// Whether a number is 0, of either sign.
pub open spec fn is_zero(v: Value) -> bool {
    v == Value::Int(0) || v == Value::Real(0u64) || v == Value::Real(0x8000_0000_0000_0000u64)
}

/// What is left of a comparison once all has moved. "One compared with 0 where
/// the factor or a sign is negative" is a box.
pub open spec fn arrived(
    q: Asked,
    name: Text,
    at: ByteSpan,
    side: Expr,
    sign: Sign,
    v: Value,
    down: bool,
) -> bool {
    if down && is_zero(v) {
        asked(q, name, at)
    } else {
        plain(q, side, sign, written_of(v), v)
    }
}

/// A side beside a whole number the query writes, as Elasticsearch asks it: "`d *
/// 49 == 1` ... it asks as `d == 1.0 / 49`". A sign and a factor move to the
/// other side, from the outermost in; `down` tells that one was negative.
pub open spec fn moved(
    q: Asked,
    name: Text,
    at: ByteSpan,
    side: Expr,
    sign: Sign,
    v: Value,
    down: bool,
) -> bool
    decreases side, 1nat, 0nat,
{
    match side.says {
        Says::Signed { minus, of } => if minus {
            moved(q, name, at, *of, mirrored(sign), negated(v), true)
        } else {
            moved(q, name, at, *of, sign, v, down)
        },
        Says::Math(_, ops) => moved_run(q, name, at, side, ops@.len(), sign, v, down),
        Says::Call { name: function, args, .. } => if args@.len() == 2 && (function@ == "multiply"@
            || function@ == "divide"@) && !(whole(q, args@[0]) && whole(q, args@[1])) {
            let divides = function@ == "divide"@;
            let left = names_a_field(args@[0]);
            let right = names_a_field(args@[1]);
            if divides && right {
                // "A divisor that names the field."
                asked(q, name, at)
            } else if left == right {
                arrived(q, name, at, side, sign, v, down)
            } else {
                let factor = if left {
                    args@[1]
                } else {
                    args@[0]
                };
                match literal_in(factor) {
                    Some(Written::Int(k)) => if k == 0 {
                        arrived(q, name, at, side, sign, v, down)
                    } else {
                        let turned = if k < 0 {
                            mirrored(sign)
                        } else {
                            sign
                        };
                        let to = solved(divides, v, k);
                        if left {
                            moved(q, name, at, args@[0], turned, to, down || k < 0)
                        } else {
                            moved(q, name, at, args@[1], turned, to, down || k < 0)
                        }
                    },
                    Some(_) => arrived(q, name, at, side, sign, v, down),
                    // "Whose factor ... is a number the query computes."
                    None => asked(q, name, at),
                }
            }
        } else {
            arrived(q, name, at, side, sign, v, down)
        },
        _ => arrived(q, name, at, side, sign, v, down),
    }
}

/// The same of the first `n` operators of a run. A part of a run that nothing
/// moves from and that is not all of it is a box: it has no expression.
pub open spec fn moved_run(
    q: Asked,
    name: Text,
    at: ByteSpan,
    side: Expr,
    n: nat,
    sign: Sign,
    v: Value,
    down: bool,
) -> bool
    decreases side, 0nat, n,
{
    match side.says {
        Says::Math(first, ops) => if n == 0 || n > ops@.len() {
            moved(q, name, at, *first, sign, v, down)
        } else {
            let op = ops@[n - 1].0;
            let e = ops@[n - 1].1;
            let before = names_a_field(*first) || exists|i: int|
                0 <= i < n - 1 && names_a_field((#[trigger] ops@[i]).1);
            let after = names_a_field(e);
            let all_whole = whole(q, *first) && forall|i: int|
                0 <= i < n ==> whole(q, (#[trigger] ops@[i]).1);
            let stays = if n == ops@.len() {
                arrived(q, name, at, side, sign, v, down)
            } else {
                asked(q, name, at)
            };
            if all_whole || !(op is Multiply || op is Divide) {
                stays
            } else if op is Divide && after {
                // "A divisor that names the field."
                asked(q, name, at)
            } else if before == after {
                stays
            } else if before {
                match literal_in(e) {
                    Some(Written::Int(k)) => if k == 0 {
                        stays
                    } else {
                        moved_run(
                            q,
                            name,
                            at,
                            side,
                            (n - 1) as nat,
                            if k < 0 {
                                mirrored(sign)
                            } else {
                                sign
                            },
                            solved(op is Divide, v, k),
                            down || k < 0,
                        )
                    },
                    Some(_) => stays,
                    None => asked(q, name, at),
                }
            } else if n > 1 {
                // The factor is computed.
                asked(q, name, at)
            } else {
                match literal_in(*first) {
                    Some(Written::Int(k)) => if k == 0 {
                        stays
                    } else {
                        moved(
                            q,
                            name,
                            at,
                            e,
                            if k < 0 {
                                mirrored(sign)
                            } else {
                                sign
                            },
                            solved(false, v, k),
                            down || k < 0,
                        )
                    },
                    Some(_) => stays,
                    None => asked(q, name, at),
                }
            }
        },
        _ => arrived(q, name, at, side, sign, v, down),
    }
}

// Comparisons.
/// A side that reads a mapped field, beside one that names none.
pub open spec fn beside_constant(
    q: Asked,
    name: Text,
    at: ByteSpan,
    side: Expr,
    sign: Sign,
    other: Expr,
) -> bool {
    let v = constant(q, other);
    if v is Missing {
        // `null`, also one that is computed when the query is planned.
        match sign {
            Sign::Eq => absent(q, side),
            Sign::Ne => !absent(q, side),
            _ => match nulled(q, side) {
                Nulled::Asks(field) => there(value_of(q, field)),
                Nulled::Fails => asked(q, name, at),
                Nulled::Stays => false,
            },
        }
    } else {
        match literal_in(other) {
            Some(Written::Int(n)) => if is_product(q, side) {
                moved(q, name, at, side, sign, v, false)
            } else {
                plain(q, side, sign, Written::Int(n), v)
            },
            Some(literal) => plain(q, side, sign, literal, v),
            // "Whose other side is a number the query computes."
            None => if is_numeric(v) && is_product(q, side) {
                asked(q, name, at)
            } else {
                plain(q, side, sign, written_of(v), v)
            },
        }
    }
}

/// Two sides that read no field that is mapped. `== null` is true of `null`
/// alone; an order with `null` has no answer.
pub open spec fn constants(q: Asked, a: Value, sign: Sign, b: Value) -> Option<bool> {
    let null = a is Missing || b is Missing;
    let equal = if null {
        a is Missing && b is Missing
    } else {
        same(q, a, b)
    };
    match sign {
        Sign::Eq => Some(equal),
        Sign::Ne => Some(!equal),
        _ => if null {
            None
        } else {
            Some(ordered(q, sign, a, b))
        },
    }
}

/// The comparisons of arithmetic with `null`, or with an optional field that no
/// index has beside another field, that are boxes. `== null` and `!= null` are
/// none; nor is an order where each such side is `null` or a remainder.
pub open spec fn boxed_run(q: Asked, left: Expr, sign: Sign, right: Expr) -> bool {
    let plainly_null = !is_order(sign) && (left.says is Null || right.says is Null);
    let excused = |side: Expr|
        run_with_null(side) ==> is_remainder(side) || (!mapped_in(q, side) && constant(
            q,
            side,
        ) is Missing);
    !plainly_null && {
        ||| optional_beside(q, left)
        ||| optional_beside(q, right)
        ||| (run_with_null(left) || run_with_null(right)) && !(is_order(sign) && excused(left)
            && excused(right))
    }
}

/// `a == b`, `a < b` and the like.
pub open spec fn comparison(q: Asked, c: Expr) -> Option<bool>
    decreases c, 1nat,
{
    match c.says {
        Says::Compare(left, sign, right) => {
            let name = text_of_sign(sign);
            if names_a_field(*left) && names_a_field(*right) {
                Some(asked(q, name, c.at))
            } else if (!names_a_field(*left) && null_in_function(*left)) || (!names_a_field(*right)
                && null_in_function(*right)) {
                Some(asked(q, name, c.at))
            } else if is_condition(*left) {
                of_condition(q, name, c.at, *left, sign, *right)
            } else if is_condition(*right) {
                of_condition(q, name, c.at, *right, mirrored(sign), *left)
            } else if boxed_run(q, *left, sign, *right) {
                Some(asked(q, name, c.at))
            } else if mapped_in(q, *left) {
                Some(beside_constant(q, name, c.at, *left, sign, *right))
            } else if mapped_in(q, *right) {
                Some(beside_constant(q, name, c.at, *right, mirrored(sign), *left))
            } else {
                constants(q, constant(q, *left), sign, constant(q, *right))
            }
        },
        _ => None,
    }
}

/// Whether a part of a condition has a `null`, a comparison or a connective.
pub open spec fn has_logic(of: Expr) -> bool {
    anywhere(
        of,
        |x: Expr|
            match x.says {
                Says::Null
                | Says::Compare(..)
                | Says::Among { .. }
                | Says::And(_)
                | Says::Or(_)
                | Says::Not(_) => true,
                _ => false,
            },
    )
}

/// "Or with null where it is `!=`, `not in`, `and`, `or` or `not`, or where a
/// part of it has a `null`, a comparison or a connective in it."
pub open spec fn tangled(c: Expr) -> bool {
    match c.says {
        Says::And(_) | Says::Or(_) | Says::Not(_) => true,
        Says::Compare(left, sign, right) => sign is Ne || has_logic(*left) || has_logic(*right),
        Says::Among { of, negated, values, .. } => negated || has_logic(*of) || exists|i: int|
            0 <= i < values@.len() && has_logic(#[trigger] values@[i]),
        Says::Call { args, .. } => exists|i: int|
            0 <= i < args@.len() && has_logic(#[trigger] args@[i]),
        _ => false,
    }
}

/// Whether a script that reads these computes `null` for one of them.
pub open spec fn some_null(q: Asked, of: Seq<Expr>) -> bool {
    ||| !exists|picks: Seq<Value>| #[trigger] are_picks(q, reads_all(of), picks)
    ||| exists|picks: Seq<Value>, i: int|
        are_picks(q, reads_all(of), picks) && 0 <= i < of.len() && #[trigger] each(
            q,
            of,
            picks,
        )[i] is Missing
}

/// Whether a condition that is asked of an event is `null` as a value: a script
/// compares a missing value.
pub open spec fn computes_null(q: Asked, c: Expr) -> bool {
    match c.says {
        Says::Compare(left, _, right) => some_null(q, seq![*left, *right]),
        Says::Among { of, .. } => some_null(q, seq![*of]),
        Says::Call { args, .. } => some_null(q, args@),
        _ => false,
    }
}

/// A condition compared with what is no field: "`(a == 1) == false`".
pub open spec fn of_condition(
    q: Asked,
    name: Text,
    at: ByteSpan,
    c: Expr,
    sign: Sign,
    other: Expr,
) -> Option<bool>
    decreases c, 3nat,
{
    if is_condition(other) {
        Some(asked(q, name, at))
    } else {
        match other.says {
            Says::Null => if tangled(c) {
                Some(asked(q, name, at))
            } else if is_order(sign) {
                // False of what is computed; no answer where it is planned.
                if settled(q, c) {
                    None
                } else {
                    Some(false)
                }
            } else {
                let null = answer(q, c) is None || (!settled(q, c) && computes_null(q, c));
                Some(null == (sign is Eq))
            },
            Says::Bool(is) => match answer(q, c) {
                Some(holds) => if !is_order(sign) {
                    Some((holds == is) == (sign is Eq))
                } else if settled(q, c) {
                    Some(ordered(q, sign, Value::Bool(holds), Value::Bool(is)))
                } else {
                    // Booleans in order, one combination after another: a box.
                    Some(asked(q, name, at))
                },
                // What is planned as `null` is not `true` and not `false`; what
                // has no answer only because a part of it is, has none here.
                None => if settled(q, c) && !is_order(sign) {
                    Some(sign is Ne)
                } else {
                    None
                },
            },
            _ => Some(asked(q, name, at)),
        }
    }
}

// Lists.
/// The operator as the query writes it.
pub open spec fn text_of_how(how: How, negated: bool) -> Text {
    let word = match how {
        How::In => "in"@,
        How::InFold => "in~"@,
        How::Is => ":"@,
        How::Like => "like"@,
        How::LikeFold => "like~"@,
        How::Regex => "regex"@,
        How::RegexFold => "regex~"@,
    };
    if negated {
        "not "@ + word
    } else {
        word
    }
}

/// The literals of a list.
pub open spec fn listed_literals(values: Seq<Expr>) -> Seq<Written> {
    values.map_values(
        |x: Expr|
            match literal_in(x) {
                Some(w) => w,
                None => Written::Null,
            },
    )
}

/// Whether all values are "literals of the kind the operator takes": `in` takes
/// any, the others texts. `null` is a box of its own.
pub open spec fn takes(how: How, values: Seq<Expr>) -> bool {
    forall|i: int|
        0 <= i < values.len() ==> (literal_in(#[trigger] values[i]) matches Some(w) && (how is In
            || w is Text || w is Null)) || values[i].says is Null
}

/// Whether the query writes `null` among the values.
pub open spec fn lists_null(values: Seq<Expr>) -> bool {
    exists|i: int| 0 <= i < values.len() && (#[trigger] values[i]).says is Null
}

/// A pattern of `*` alone, which "asks whether there is a value".
pub open spec fn stars(pattern: Text) -> bool {
    pattern.len() > 0 && forall|i: int| 0 <= i < pattern.len() ==> #[trigger] pattern[i] == '*'
}

/// A `like` pattern that is one text: not empty, with no wildcard.
pub open spec fn exact(pattern: Text) -> bool {
    pattern.len() > 0 && !pattern.contains('*') && !pattern.contains('?')
}

/// Whether a list is false of a `null` that is planned, and else has no answer:
/// where Elasticsearch makes of it `== "text"` or "whether there is a value".
pub open spec fn false_of_null(how: How, among: Seq<Written>) -> bool {
    let all = |is: spec_fn(Text) -> bool|
        forall|i: int| 0 <= i < among.len() ==> (#[trigger] among[i] matches Written::Text(p) && is(
            p,
        ));
    let some = |is: spec_fn(Text) -> bool|
        exists|i: int| 0 <= i < among.len() && (#[trigger] among[i] matches Written::Text(p) && is(
            p,
        ));
    match how {
        How::In | How::InFold => false,
        How::Is | How::LikeFold => all(|p: Text| stars(p)),
        How::Like => all(|p: Text| stars(p) || exact(p)),
        // The expressions of a list are one expression.
        How::Regex => some(|p: Text| matches_all(p)) || (among.len() > 0 && (
        among[0] matches Written::Text(first) && one_text_in(first) is Some && all(
            |p: Text| one_text_in(p) == one_text_in(first),
        ))),
        How::RegexFold => some(|p: Text| matches_all(p)),
    }
}

/// Whether what is looked for, which reads a mapped field, is among the
/// literals.
pub open spec fn finds(q: Asked, how: How, of: Expr, among: Seq<Written>) -> bool {
    let side = bare(q, of);
    match side.says {
        Says::Field { name, .. } => index_finds(q, how, value_of(q, name@), among),
        _ => exists|picks: Seq<Value>| #[trigger]
            are_picks(q, reads(of), picks) && !(computed(q, of, picks) is Missing) && script_finds(
                q,
                how,
                computed(q, of, picks),
                among,
                false,
            ),
    }
}

/// `a in (...)`, `a : "..."`, `like` and `regex`.
pub open spec fn listing(q: Asked, c: Expr) -> Option<bool>
    decreases c, 1nat,
{
    match c.says {
        Says::Among { of, negated, how, values } => {
            let name = text_of_how(how, negated);
            let among = listed_literals(values@);
            let truths = forall|i: int|
                0 <= i < values@.len() ==> (#[trigger] values@[i]).says == Says::Bool(true);
            if !takes(how, values@) || (!names_a_field(*of) && null_in_function(*of)) {
                Some(asked(q, name, c.at))
            } else if is_condition(*of) && !settled(q, *of) && !(how is In && truths) {
                Some(asked(q, name, c.at))
            } else if lists_null(values@) && !(how is In) && !((how is Is || how is InFold)
                && !is_field(bare(q, *of))) {
                Some(asked(q, name, c.at))
            } else if how is In && forall|i: int|
                0 <= i < values@.len() ==> (#[trigger] values@[i]).says is Null {
                // "With nothing else in it `not in` does not either."
                None
            } else if is_condition(*of) && !settled(q, *of) {
                // `(a == 1) in (true)`.
                match answer(q, *of) {
                    Some(holds) => Some(holds != negated),
                    None => None,
                }
            } else if !mapped_in(q, *of) {
                let v = if is_condition(*of) {
                    match answer(q, *of) {
                        Some(holds) => Value::Bool(holds),
                        None => Value::Missing,
                    }
                } else {
                    constant(q, *of)
                };
                if v is Missing {
                    if false_of_null(how, among) {
                        Some(negated)
                    } else {
                        None
                    }
                } else if script_finds(q, how, v, among, true) {
                    Some(!negated)
                } else if lists_null(values@) {
                    // A constant that is not found beside a `null`.
                    None
                } else {
                    Some(negated)
                }
            } else {
                Some(finds(q, how, *of, among) != negated)
            }
        },
        _ => None,
    }
}

// Calls.
/// A function's name as the query writes it, with its `~`.
pub open spec fn text_of_call(name: Text, folded: bool) -> Text {
    if folded {
        name + "~"@
    } else {
        name
    }
}

/// The arguments a page allows, and texts after a field.
pub open spec fn allowed(q: Asked, name: Text, args: Seq<Expr>) -> bool {
    &&& args.len() >= 2
    &&& name != "cidrMatch"@ ==> args.len() == 2
    &&& is_field(bare(q, args[0])) ==> forall|i: int|
        1 <= i < args.len() ==> (#[trigger] args[i]).says is Text
}

/// The texts of the arguments after the first.
pub open spec fn texts_after(args: Seq<Expr>) -> Seq<Text> {
    args.drop_first().map_values(
        |x: Expr|
            match x.says {
                Says::Text(t) => t@,
                _ => Seq::empty(),
            },
    )
}

/// The values of arguments that read no mapped field.
pub open spec fn constant_args(q: Asked, args: Seq<Expr>) -> Seq<Value> {
    args.map_values(|x: Expr| constant(q, x))
}

/// A call as a condition: `startsWith`, `endsWith`, `stringContains` or
/// `cidrMatch`; any other is no condition.
pub open spec fn call(q: Asked, c: Expr) -> Option<bool> {
    match c.says {
        Says::Call { name, folded, args } => if !is_predicate(name@) {
            Some(unread(q, c.at) == Value::Bool(true))
        } else if !allowed(q, name@, args@) {
            Some(asked(q, text_of_call(name@, folded), c.at))
        } else {
            let first = bare(q, args@[0]);
            match first.says {
                Says::Field { name: field, optional } => if optional && !is_mapped(q, field@) {
                    None
                } else {
                    Some(
                        index_holds(q, name@, folded, value_of(q, field@), texts_after(args@)),
                    )
                },
                Says::Unnamed(_) => Some(asked(q, text_of_call(name@, folded), c.at)),
                _ => if !mapped_in(q, c) {
                    let given = constant_args(q, args@);
                    if exists|i: int| 0 <= i < given.len() && #[trigger] given[i] is Missing {
                        None
                    } else {
                        Some(script_holds(q, name@, folded, given))
                    }
                } else {
                    Some(
                        exists|picks: Seq<Value>| #[trigger]
                            are_picks(q, reads_all(args@), picks) && script_holds(
                                q,
                                name@,
                                folded,
                                each(q, args@, picks),
                            ),
                    )
                },
            }
        },
        _ => None,
    }
}

// Conditions.
/// Whether Elasticsearch knows the value of a condition when it plans the query:
/// it reads no mapped field, or a part that it knows decides it. `in` with
/// nothing but `null` is `null`.
pub open spec fn settled(q: Asked, c: Expr) -> bool
    decreases c, 0nat,
{
    match c.says {
        Says::And(parts) => {
            ||| exists|i: int|
                0 <= i < parts@.len() && settled(q, #[trigger] parts@[i]) && answer(q, parts@[i])
                    == Some(false)
            ||| forall|i: int| 0 <= i < parts@.len() ==> settled(q, #[trigger] parts@[i])
        },
        Says::Or(parts) => {
            ||| exists|i: int|
                0 <= i < parts@.len() && settled(q, #[trigger] parts@[i]) && answer(q, parts@[i])
                    == Some(true)
            ||| forall|i: int| 0 <= i < parts@.len() ==> settled(q, #[trigger] parts@[i])
        },
        Says::Not(a) => settled(q, *a),
        Says::Compare(left, _, right) => {
            ||| !mapped_in(q, c)
            ||| is_condition(*left) && !mapped_in(q, *right) && settled(q, *left)
            ||| is_condition(*right) && !mapped_in(q, *left) && settled(q, *right)
        },
        Says::Among { how, values, .. } => {
            ||| !mapped_in(q, c)
            ||| how is In && forall|i: int|
                0 <= i < values@.len() ==> (#[trigger] values@[i]).says is Null
        },
        _ => !mapped_in(q, c),
    }
}

/// Whether a condition holds, and None where it "has no answer".
pub open spec fn answer(q: Asked, c: Expr) -> Option<bool>
    decreases c, 2nat,
{
    match c.says {
        // "`and` with one has none", but what is `false` when planned decides.
        Says::And(parts) => if exists|i: int|
            0 <= i < parts@.len() && settled(q, #[trigger] parts@[i]) && answer(q, parts@[i])
                == Some(false) {
            Some(false)
        } else if exists|i: int|
            0 <= i < parts@.len() && answer(q, #[trigger] parts@[i]) is None {
            None
        } else {
            Some(
                forall|i: int|
                    0 <= i < parts@.len() ==> answer(q, #[trigger] parts@[i]) == Some(true),
            )
        },
        // "`or` leaves it out": it is left where all else is `false` when planned.
        Says::Or(parts) => if exists|i: int|
            0 <= i < parts@.len() && answer(q, #[trigger] parts@[i]) == Some(true) {
            Some(true)
        } else if (exists|i: int|
            0 <= i < parts@.len() && answer(q, #[trigger] parts@[i]) is None) && forall|i: int|
            0 <= i < parts@.len() ==> answer(q, #[trigger] parts@[i]) is None || settled(
                q,
                parts@[i],
            ) {
            None
        } else {
            Some(false)
        },
        // "`not` of one has none."
        Says::Not(a) => match answer(q, *a) {
            Some(holds) => Some(!holds),
            None => None,
        },
        Says::Compare(..) => comparison(q, c),
        Says::Among { .. } => listing(q, c),
        Says::Call { .. } => call(q, c),
        Says::Null => None,
        Says::Bool(is) => Some(is),
        // A field is `field == true`, and `null` where no index has it.
        Says::Field { name, optional } => if optional && !is_mapped(q, name@) {
            None
        } else {
            Some(of_index(q, name@, type_in(q, c), Sign::Eq, Written::Bool(true)))
        },
        // No condition at all.
        _ => Some(unread(q, c.at) == Value::Bool(true)),
    }
}

// Where Elasticsearch and the lowering are known to differ (#5550), so that a
// proof can leave these out.
/// Whether ECS has a field as a `float`, whose values and literals it rounds: a
/// table. Nothing here says what that changes.
pub uninterp spec fn is_float(name: Text) -> bool;

/// A condition that reads a `float` field.
pub open spec fn reads_a_float(q: Asked, c: Expr) -> bool {
    q.ecs && anywhere(c, |x: Expr| x.says matches Says::Field { name, .. } && is_float(name@))
}

/// A comparison of computed doubles with 0, or in order: Java puts -0.0 before
/// 0.0, and the values computed here have no sign at 0.
pub open spec fn may_compare_minus_zero(q: Asked, c: Expr) -> bool {
    anywhere(
        c,
        |x: Expr|
            x.says matches Says::Compare(left, sign, right) && (!whole(q, *left) && (is_run(*left)
                || (*left).says is Signed) && (is_order(sign) || is_zero(constant(q, *right)))
                || !whole(q, *right) && (is_run(*right) || (*right).says is Signed) && (is_order(
                sign,
            ) || is_zero(constant(q, *left)))),
    )
}

/// Whether a pattern has "`**`" or "`*?`" in it.
pub open spec fn has_a_star_over_nothing(p: Text) -> bool {
    exists|j: int|
        0 <= j < p.len() - 1 && #[trigger] p[j] == '*' && (p[j + 1] == '*' || p[j + 1] == '?')
}

/// A `regex` of such a pattern, which finds no empty text.
pub open spec fn regex_of_a_star(c: Expr) -> bool {
    anywhere(
        c,
        |x: Expr|
            x.says matches Says::Among { how, values, .. } && (how is Regex || how is RegexFold)
                && exists|i: int|
                0 <= i < values@.len() && (
                (#[trigger] values@[i]).says matches Says::Text(p) && has_a_star_over_nothing(p@)),
    )
}

/// "`null` or a constant on the left of a list" with a `null`, where it is
/// `null` or not found: it has no answer.
pub open spec fn lists_beside_null(q: Asked, c: Expr) -> bool {
    anywhere(
        c,
        |x: Expr|
            x.says matches Says::Among { of, values, .. } && !names_a_field(*of) && (constant(
                q,
                *of,
            ) is Missing || lists_null(values@)),
    )
}

/// "Constants compared as doubles": `0 == -0.0` is false.
pub open spec fn compares_constants(c: Expr) -> bool {
    anywhere(
        c,
        |x: Expr|
            x.says matches Says::Compare(left, _, right) && !names_a_field(*left) && !names_a_field(
                *right,
            ),
    )
}

} // verus!
