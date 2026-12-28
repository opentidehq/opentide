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
    all_stars, are_picks, as_double, calc_of, computed, index_finds, index_holds, is_below,
    is_field, is_numeric, literal_in, matches_all, names_a_field, negated, number_written,
    one_text_in, reads, real_literal, run_from, run_reads, run_values, same_number, script_finds,
    script_holds, signed, to_float, too_long, type_in, zero_signed,
};
#[cfg(verus_keep_ghost)]
use super::{Asked, asked, is_float, is_mapped, open_name, read_as, unread, value_of};
#[cfg(verus_keep_ghost)]
use crate::esql::value::Ty;
#[cfg(verus_keep_ghost)]
use crate::index::Order;
#[cfg(verus_keep_ghost)]
use crate::indexed::{
    Stands, Written, beside, compared, is_address, is_literal, is_ranged, itself, own_address,
    sign_of, some_value,
};
#[cfg(verus_keep_ghost)]
use crate::told::{second, there};
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{
    Calc, Expr, How, Says, Sign, lemma_parts_smaller, parts_of, same_says,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Op;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{
    Operation, arithmetic, divide, down, is_finite, nearest, real_value,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one, scaled, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Quotient;
use vstd::prelude::*;

verus! {

// The shape of a tree.
/// Whether an expression, or a part of it, is so.
pub open spec fn anywhere(of: Expr, is: spec_fn(Expr) -> bool) -> bool
    decreases of,
    via anywhere_ends
{
    is(of) || exists|i: int| 0 <= i < parts_of(of).len() && anywhere(#[trigger] parts_of(of)[i], is)
}

#[via_fn]
proof fn anywhere_ends(of: Expr, is: spec_fn(Expr) -> bool) {
    lemma_parts_smaller(of);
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
        |x: Expr| x.says matches Says::Field { name, optional } && optional && !is_mapped(q, name@),
    )
}

/// Whether the query writes `null` in it.
pub open spec fn has_null(of: Expr) -> bool {
    anywhere(of, |x: Expr| x.says is Null)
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

/// Whether it is `substring` or `indexOf`, whose places "read as a default" where
/// they are missing.
pub open spec fn has_places(of: Expr) -> bool {
    of.says matches Says::Call { name, args, .. } && (name@ == "substring"@ || name@ == "indexOf"@)
        && args@.len() >= 2
}

/// The value of an expression that reads no field that is mapped: `null` where
/// it names a field, for "a function of a missing value gives null", but for what
/// a missing place leaves.
pub open spec fn constant(q: Asked, of: Expr) -> Value {
    if of.says is Null || names_a_field(of) && !has_places(of) {
        Value::Missing
    } else {
        match literal_in(of) {
            Some(w) => itself(w),
            None => computed(q, of, Seq::new(reads(of).len(), |i: int| Value::Missing)),
        }
    }
}

/// The literal that a computed constant is.
pub open spec fn written_of(v: Value) -> Written {
    match v {
        Value::Str(text) => Written::Text(text),
        Value::Int(n) => Written::Int(n),
        Value::Real(bits) => real_literal(bits),
        Value::Bool(is) => Written::Bool(is),
        _ => Written::Null,
    }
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
/// with a literal "as it is written": a text is never a number.
pub open spec fn same(q: Asked, a: Value, b: Value) -> bool {
    same_number(a, b) || ((a is Str && b is Str) || (a is Bool && b is Bool) || (a is Time
        && b is Time)) && a == b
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

// Doubles: a `double` field holds doubles, and a literal beside it is read as
// one. "A `float` field holds the nearest number of that type", and a literal
// beside one is rounded too.
/// Whether the index holds a field as a `float`.
pub open spec fn holds_float(q: Asked, name: Text) -> bool {
    is_float(read_as(q.renamed, name), q.ecs)
}

/// The bits of a number as a double.
pub open spec fn bits_of(v: Value) -> u64 {
    match v {
        Value::Real(bits) => bits,
        Value::Int(n) => match nearest(n, 1) {
            Some(bits) => bits,
            None => 0,
        },
        _ => 0,
    }
}

/// A number as a field of doubles reads it, `narrow` where the field is a
/// `float`; anything else as it is.
pub open spec fn held(v: Value, narrow: bool) -> Value {
    if !is_numeric(v) {
        v
    } else if narrow {
        Value::Real(to_float(bits_of(v)))
    } else {
        Value::Real(bits_of(v))
    }
}

/// What a literal stands for beside a field.
pub open spec fn readings(q: Asked, name: Text, ty: Ty, literal: Written) -> Seq<Stands> {
    let of = beside(literal, ty);
    if ty is Double {
        of.map_values(
            |x: Stands|
                match x {
                    Stands::Value(v) => Stands::Value(held(v, holds_float(q, name))),
                    _ => x,
                },
        )
    } else {
        of
    }
}

/// Minus zero as a double.
pub open spec fn minus_zero() -> Value {
    Value::Real(0x8000_0000_0000_0000u64)
}

/// Whether a value of a field is beside minus zero as a sign says, by Java's
/// order, in which it is below 0. A field "is taken to hold no minus zero".
pub open spec fn beside_minus_zero(sign: Sign) -> spec_fn(Value) -> bool {
    |one: Value|
        is_numeric(one) && if is_order(sign) {
            places(order_of(sign), as_double(one), as_double(minus_zero()))
        } else {
            as_double(one) == as_double(minus_zero())
        }
}

// A side beside a literal.
/// "What reads a field alone beside a literal" is asked of the index: "some value
/// of the field" meets it, and `!=` when none is equal.
pub open spec fn of_index(q: Asked, name: Text, ty: Ty, sign: Sign, literal: Written) -> bool {
    let v = value_of(q, name);
    let of = readings(q, name, ty, literal);
    if ty is Double && of == seq![Stands::Value(minus_zero())] {
        some_value(v, beside_minus_zero(sign)) != (sign is Ne)
    } else {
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
}

/// The field that stands under signs alone, and whether they turn its sign: "a
/// sign before a field goes over to the literal".
pub open spec fn signed_field(of: Expr) -> Option<(Expr, bool)>
    decreases of,
{
    match of.says {
        Says::Field { .. } => Some((of, false)),
        Says::Signed { minus, of: a } => match signed_field(*a) {
            Some((field, turned)) => Some((field, turned != minus)),
            None => None,
        },
        _ => None,
    }
}

/// A literal after a sign that turns has gone over to it.
pub open spec fn gone_over(turned: bool, of: Written) -> Written {
    match signed(true, Some(of)) {
        Some(other) => if turned {
            other
        } else {
            of
        },
        None => of,
    }
}

/// Whether a computed value is as a sign says beside another.
pub open spec fn meets(q: Asked, x: Value, sign: Sign, v: Value) -> bool {
    &&& !(x is Missing)
    &&& if is_order(sign) {
        ordered(q, sign, x, v)
    } else {
        same(q, x, v)
    }
}

/// Whether some value a script computes is so.
pub open spec fn some_computed(q: Asked, side: Expr, sign: Sign, v: Value) -> bool {
    exists|picks: Seq<Value>| #[trigger]
        are_picks(q, reads(side), picks) && meets(q, computed(q, side, picks), sign, v)
}

/// A side beside a literal that is not `null`: of the index where it is a field,
/// and else of a script, where "`!=`" is true of a value that is missing.
pub open spec fn plain(q: Asked, side: Expr, sign: Sign, literal: Written, v: Value) -> bool {
    match signed_field(bare(q, side)) {
        Some((field, turned)) => match field.says {
            Says::Field { name, .. } => of_index(
                q,
                name@,
                type_in(q, field),
                if turned {
                    mirrored(sign)
                } else {
                    sign
                },
                gone_over(turned, literal),
            ),
            _ => false,
        },
        None => match sign {
            Sign::Ne => !some_computed(q, side, Sign::Eq, v),
            _ => some_computed(q, side, sign, v),
        },
    }
}

/// "`== null` asks whether there is no value": of what a script computes, whether
/// some combination gives none.
pub open spec fn absent(q: Asked, side: Expr) -> bool {
    let of = bare(q, side);
    match of.says {
        Says::Field { name, .. } => !there(value_of(q, name@)),
        _ => exists|picks: Seq<Value>| #[trigger]
            are_picks(q, reads(side), picks) && computed(q, side, picks) is Missing,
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
        Says::Math(first, ops) => !too_long(ops@) && ops@.len() > 0 && (ops@.last().0 is Multiply
            || ops@.last().0 is Divide) && !(whole(q, *first) && forall|i: int|
            0 <= i < ops@.len() ==> whole(q, (#[trigger] ops@[i]).1)),
        Says::Call { name, args, .. } => args@.len() == 2 && (name@ == "multiply"@ || name@
            == "divide"@) && !(whole(q, args@[0]) && whole(q, args@[1])),
        _ => false,
    }
}

/// What the other side becomes when a factor `k` moves to it: divided by it,
/// and multiplied by a divisor, as doubles. 0 by a negative one is -0.0.
pub open spec fn solved(divisor: bool, v: Value, k: int) -> Value {
    let x = match v {
        Value::Int(n) => real_value(n, 1),
        _ => v,
    };
    let to = if divisor {
        arithmetic(Operation::Multiply, x, Value::Int(k))
    } else {
        divide(x, Value::Int(k), Quotient::Real)
    };
    zero_signed(to, is_below(x) != (k < 0))
}

/// What a factor or divisor does.
pub ghost enum Factor {
    /// A whole number the query writes, other than 0: it moves.
    Moves(int),
    /// Any other number the query writes: it stays.
    Stays,
    /// "A number the query computes and does not write": a box.
    Computed,
}

/// The same of an expression.
pub open spec fn factor_of(of: Expr) -> Factor {
    match literal_in(of) {
        Some(Written::Int(k)) => if k == 0 {
            Factor::Stays
        } else {
            Factor::Moves(k)
        },
        Some(_) => Factor::Stays,
        None => Factor::Computed,
    }
}

/// The sign after a factor has moved.
pub open spec fn turned_by(sign: Sign, k: int) -> Sign {
    if k < 0 {
        mirrored(sign)
    } else {
        sign
    }
}

/// Whether what the first `n` operators of a run compute is beside a value as a
/// sign says, from some value of each field they read.
pub open spec fn some_prefix(
    q: Asked,
    first: Expr,
    ops: Seq<(Calc, Expr)>,
    n: nat,
    sign: Sign,
    v: Value,
) -> bool {
    let k = reads(first).len() as int;
    exists|picks: Seq<Value>| #[trigger]
        are_picks(q, reads(first) + run_reads(ops.take(n as int)), picks) && meets(
            q,
            run_from(
                q,
                computed(q, first, picks.take(k)),
                type_in(q, first),
                ops,
                run_values(q, ops.take(n as int), picks.skip(k)),
                n,
            ),
            sign,
            v,
        )
}

/// What is left of a run when the factors after its first `n` operators have
/// moved: all of it as any side, and a part of it computed by a script.
pub open spec fn left_of(q: Asked, side: Expr, n: nat, sign: Sign, v: Value) -> bool {
    match side.says {
        Says::Math(first, ops) => if n >= ops@.len() {
            plain(q, side, sign, written_of(v), v)
        } else {
            match sign {
                Sign::Ne => !some_prefix(q, *first, ops@, n, Sign::Eq, v),
                _ => some_prefix(q, *first, ops@, n, sign, v),
            }
        },
        _ => false,
    }
}

/// A side beside a whole number the query writes, as Elasticsearch asks it: "`d *
/// 49 == 1` ... it asks as `d == 1.0 / 49`". A sign and a factor move to the
/// other side, from the outermost in.
pub open spec fn moved(q: Asked, name: Text, at: ByteSpan, side: Expr, sign: Sign, v: Value) -> bool
    decreases side, 3nat, 0nat, 0nat,
{
    match side.says {
        Says::Signed { minus, of } => if minus {
            moved(q, name, at, *of, mirrored(sign), negated(v))
        } else {
            moved(q, name, at, *of, sign, v)
        },
        Says::Math(_, ops) => moved_run(q, name, at, side, ops@.len(), sign, v),
        Says::Call { .. } => moved_call(q, name, at, side, sign, v),
        _ => plain(q, side, sign, written_of(v), v),
    }
}

/// The same of `multiply` and `divide`.
pub open spec fn moved_call(
    q: Asked,
    name: Text,
    at: ByteSpan,
    side: Expr,
    sign: Sign,
    v: Value,
) -> bool
    decreases side, 2nat, 0nat, 0nat,
{
    let stays = plain(q, side, sign, written_of(v), v);
    match side.says {
        Says::Call { name: function, args, .. } => if args@.len() == 2 && (function@ == "multiply"@
            || function@ == "divide"@) && !(whole(q, args@[0]) && whole(q, args@[1])) {
            let divides = function@ == "divide"@;
            let left = names_a_field(args@[0]);
            let right = names_a_field(args@[1]);
            if divides && right {
                // "A divisor that names the field."
                asked(q, name, at)
            } else if left == right {
                stays
            } else {
                match factor_of(
                    if left {
                        args@[1]
                    } else {
                        args@[0]
                    },
                ) {
                    Factor::Moves(k) => if left {
                        moved(q, name, at, args@[0], turned_by(sign, k), solved(divides, v, k))
                    } else {
                        moved(q, name, at, args@[1], turned_by(sign, k), solved(divides, v, k))
                    },
                    Factor::Stays => stays,
                    Factor::Computed => asked(q, name, at),
                }
            }
        } else {
            stays
        },
        _ => stays,
    }
}

/// The same of the first `n` operators of a run: the factor of the last of them
/// moves, or what is left stays.
pub open spec fn moved_run(
    q: Asked,
    name: Text,
    at: ByteSpan,
    side: Expr,
    n: nat,
    sign: Sign,
    v: Value,
) -> bool
    decreases side, 1nat, n, 1nat,
{
    match side.says {
        Says::Math(first, ops) => if n == 0 || n > ops@.len() {
            moved(q, name, at, *first, sign, v)
        } else {
            let op = ops@[n - 1].0;
            let before = names_a_field(*first) || exists|i: int|
                0 <= i < n - 1 && names_a_field((#[trigger] ops@[i]).1);
            let after = names_a_field(ops@[n - 1].1);
            let all_whole = whole(q, *first) && forall|i: int|
                0 <= i < n ==> whole(q, (#[trigger] ops@[i]).1);
            if all_whole || !(op is Multiply || op is Divide) {
                left_of(q, side, n, sign, v)
            } else if op is Divide && after {
                // "A divisor that names the field."
                asked(q, name, at)
            } else if before == after {
                left_of(q, side, n, sign, v)
            } else if before {
                moved_factor(q, name, at, side, n, sign, v)
            } else if n > 1 {
                // The factor is computed.
                asked(q, name, at)
            } else {
                moved_first(q, name, at, side, sign, v)
            }
        },
        _ => plain(q, side, sign, written_of(v), v),
    }
}

/// The operand after the `n`th operator is the factor: it moves, and then the
/// operators before it are looked at.
pub open spec fn moved_factor(
    q: Asked,
    name: Text,
    at: ByteSpan,
    side: Expr,
    n: nat,
    sign: Sign,
    v: Value,
) -> bool
    decreases side, 1nat, n, 0nat,
{
    match side.says {
        Says::Math(_, ops) => if !(0 < n <= ops@.len()) {
            false
        } else {
            match factor_of(ops@[n - 1].1) {
                Factor::Moves(k) => moved_run(
                    q,
                    name,
                    at,
                    side,
                    (n - 1) as nat,
                    turned_by(sign, k),
                    solved(ops@[n - 1].0 is Divide, v, k),
                ),
                Factor::Stays => left_of(q, side, n, sign, v),
                Factor::Computed => asked(q, name, at),
            }
        },
        _ => false,
    }
}

/// The first operand of a run is the factor of the second: `49 * d`.
pub open spec fn moved_first(
    q: Asked,
    name: Text,
    at: ByteSpan,
    side: Expr,
    sign: Sign,
    v: Value,
) -> bool
    decreases side, 1nat, 0nat, 0nat,
{
    match side.says {
        Says::Math(first, ops) => if ops@.len() == 0 {
            false
        } else {
            match factor_of(*first) {
                Factor::Moves(k) => moved(
                    q,
                    name,
                    at,
                    ops@[0].1,
                    turned_by(sign, k),
                    solved(false, v, k),
                ),
                Factor::Stays => left_of(q, side, 1, sign, v),
                Factor::Computed => asked(q, name, at),
            }
        },
        _ => false,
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
                moved(q, name, at, side, sign, v)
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

/// Which kind a value is of: a number, a text, a truth value, or another.
pub open spec fn family(v: Value) -> nat {
    if is_numeric(v) {
        0
    } else if v is Str {
        1
    } else if v is Bool {
        2
    } else {
        3
    }
}

/// Two sides that read no field that is mapped. `== null` is true of `null`
/// alone; an order with `null` has no answer, and so has "a comparison of a
/// constant text with a constant number", or of any two kinds.
pub open spec fn constants(q: Asked, a: Value, sign: Sign, b: Value) -> Option<bool> {
    let null = a is Missing || b is Missing;
    let equal = if null {
        a is Missing && b is Missing
    } else {
        same(q, a, b)
    };
    if !null && family(a) != family(b) {
        None
    } else {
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
pub open spec fn comparison(q: Asked, whole: Expr, c: Expr) -> Option<bool>
    decreases c, 1nat,
{
    match c.says {
        Says::Compare(left, sign, right) => {
            let name = text_of_sign(sign);
            if names_a_field(*left) && names_a_field(*right) {
                Some(asked(q, name, c.at))
            } else if is_condition(*left) {
                of_condition(q, whole, name, c.at, *left, sign, *right)
            } else if is_condition(*right) {
                of_condition(q, whole, name, c.at, *right, mirrored(sign), *left)
            } else {
                of_values(q, whole, name, c.at, *left, sign, *right)
            }
        },
        _ => None,
    }
}

/// The same of two sides of which none is a condition, and not both name a field.
pub open spec fn of_values(
    q: Asked,
    whole: Expr,
    name: Text,
    at: ByteSpan,
    left: Expr,
    sign: Sign,
    right: Expr,
) -> Option<bool> {
    if boxed_run(q, left, sign, right) || twice_box(q, whole, left, sign, right) || twice_box(
        q,
        whole,
        right,
        sign,
        left,
    ) {
        Some(asked(q, name, at))
    } else if mapped_in(q, left) {
        Some(beside_constant(q, name, at, left, sign, right))
    } else if mapped_in(q, right) {
        Some(beside_constant(q, name, at, right, mirrored(sign), left))
    } else {
        constants(q, constant(q, left), sign, constant(q, right))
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
    exists|picks: Seq<Value>, i: int|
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
    whole: Expr,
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
                if settled(q, whole, c) {
                    None
                } else {
                    Some(false)
                }
            } else {
                let null = answer(q, whole, c) is None || (!settled(q, whole, c) && computes_null(
                    q,
                    c,
                ));
                Some(null == (sign is Eq))
            },
            Says::Bool(is) => match answer(q, whole, c) {
                Some(holds) => if !is_order(sign) {
                    Some((holds == is) == (sign is Eq))
                } else if settled(q, whole, c) {
                    Some(ordered(q, sign, Value::Bool(holds), Value::Bool(is)))
                } else {
                    // Booleans in order, one combination after another: a box.
                    Some(asked(q, name, at))
                },
                // What is planned as `null` is not `true` and not `false`; what
                // has no answer only because a part of it is, has none here.
                None => if settled(q, whole, c) && !is_order(sign) {
                    Some(sign is Ne)
                } else {
                    None
                },
            },
            _ => Some(asked(q, name, at)),
        }
    }
}

// What an `or` rounds: "Elasticsearch makes `==` of a list of one, and a list
// of two `==`, so where that rounds another number it is a box".
/// An expression without a `+` before it, which Elasticsearch drops.
pub open spec fn unplussed(of: Expr) -> Expr
    decreases of,
{
    match of.says {
        Says::Signed { minus, of: a } => if minus {
            of
        } else {
            unplussed(*a)
        },
        _ => of,
    }
}

/// Whether a condition has an `or`, or a negation of an `and`; `(a and b) == false` is
/// a negation too.
pub open spec fn ored_below(of: Expr, negated: bool) -> bool
    decreases of,
    via ored_below_ends
{
    of.says is Or || (of.says is And && negated) || exists|i: int|
        0 <= i < parts_of(of).len() && ored_below(
            #[trigger] parts_of(of)[i],
            negated || of.says is Not || of.says is Compare,
        )
}

#[via_fn]
proof fn ored_below_ends(of: Expr, negated: bool) {
    lemma_parts_smaller(of);
}

/// Whether Elasticsearch may make an `or` in a condition.
pub open spec fn is_ored(whole: Expr) -> bool {
    ored_below(whole, false)
}

/// Whether the query writes a number.
pub open spec fn is_number(of: Expr) -> bool {
    literal_in(of) matches Some(w) && (w is Int || w is Real)
}

/// Whether a script computes it from a field.
pub open spec fn is_worked_out(of: Expr) -> bool {
    names_a_field(of) && !is_field(of)
}

/// What a script computes and compares with a number, or looks for in a list of
/// `in`, in the order written.
pub open spec fn looked_for(of: Expr) -> Seq<Expr>
    decreases of, 1nat, 0nat,
{
    match of.says {
        Says::Compare(left, _, right) => if is_worked_out(*left) && is_number(*right) {
            seq![unplussed(*left)]
        } else if is_worked_out(*right) && is_number(*left) {
            seq![unplussed(*right)]
        } else {
            looked_for_in(of, parts_of(of).len())
        },
        Says::Among { of: x, how, .. } => if how is In && is_worked_out(*x) {
            seq![unplussed(*x)]
        } else {
            looked_for_in(of, parts_of(of).len())
        },
        _ => looked_for_in(of, parts_of(of).len()),
    }
}

/// The same in the first `n` parts.
pub open spec fn looked_for_in(of: Expr, n: nat) -> Seq<Expr>
    decreases of, 0nat, n,
    via looked_for_in_ends
{
    if n == 0 || n > parts_of(of).len() {
        Seq::empty()
    } else {
        looked_for_in(of, (n - 1) as nat) + looked_for(parts_of(of)[n - 1])
    }
}

#[via_fn]
proof fn looked_for_in_ends(of: Expr, n: nat) {
    lemma_parts_smaller(of);
}

/// Whether the whole condition looks for this more than once, where Elasticsearch
/// may make one list of what it looks for.
pub open spec fn is_twice(whole: Expr, side: Expr) -> bool {
    is_ored(whole) && exists|i: int, j: int|
        0 <= i < j < looked_for(whole).len() && same_says(
            #[trigger] looked_for(whole)[i],
            #[trigger] looked_for(whole)[j],
        ) && same_says(looked_for(whole)[j], side)
}

/// The kind of number an expression gives, as a list takes it.
pub ghost enum Kind {
    Whole,
    Float,
    Double,
    /// The mapping of a field would say.
    Unknown,
}

pub open spec fn kind_of_type(ty: Ty) -> Kind {
    match ty {
        Ty::Int | Ty::Long => Kind::Whole,
        Ty::Double => Kind::Double,
        _ => Kind::Unknown,
    }
}

/// The kind of what is computed from two numbers.
pub open spec fn common(a: Kind, b: Kind) -> Kind {
    if a is Double || b is Double {
        Kind::Double
    } else if a is Unknown || b is Unknown {
        Kind::Unknown
    } else if a is Float || b is Float {
        Kind::Float
    } else {
        Kind::Whole
    }
}

/// The kind of a number an expression gives: that of its type, but for `float`
/// fields and what is computed from them.
pub open spec fn number_kind(q: Asked, of: Expr) -> Kind
    decreases of, 1nat, 0nat,
    via number_kind_ends
{
    match of.says {
        Says::Field { name, .. } => if holds_float(q, name@) {
            Kind::Float
        } else {
            kind_of_type(type_in(q, of))
        },
        Says::Signed { of: a, .. } => number_kind(q, *a),
        Says::Math(..) => kind_of_parts(q, of, parts_of(of).len()),
        Says::Call { name, .. } => if calc_of(name@) is Some && parts_of(of).len() > 0 {
            kind_of_parts(q, of, parts_of(of).len())
        } else if calc_of(name@) is Some {
            Kind::Unknown
        } else {
            kind_of_type(type_in(q, of))
        },
        _ => kind_of_type(type_in(q, of)),
    }
}

#[via_fn]
proof fn number_kind_ends(q: Asked, of: Expr) {
    lemma_parts_smaller(of);
}

/// The kind of what is computed from the first `n` parts.
pub open spec fn kind_of_parts(q: Asked, of: Expr, n: nat) -> Kind
    decreases of, 0nat, n,
    via kind_of_parts_ends
{
    if n == 0 || n > parts_of(of).len() {
        Kind::Whole
    } else if n == 1 {
        number_kind(q, parts_of(of)[0])
    } else {
        common(kind_of_parts(q, of, (n - 1) as nat), number_kind(q, parts_of(of)[n - 1]))
    }
}

#[via_fn]
proof fn kind_of_parts_ends(q: Asked, of: Expr, n: nat) {
    lemma_parts_smaller(of);
}

/// Whether the mapping or the writing of a number says it is no whole one.
pub open spec fn double_typed(q: Asked, of: Expr) -> bool
    decreases of,
    via double_typed_ends
{
    match of.says {
        Says::Number(text) => number_written(text@) matches Some(Written::Real(..)),
        Says::Field { .. } => type_in(q, of) is Double,
        Says::Signed { of: a, .. } => double_typed(q, *a),
        Says::Math(..) => exists|i: int|
            0 <= i < parts_of(of).len() && double_typed(q, #[trigger] parts_of(of)[i]),
        Says::Call { name, .. } => calc_of(name@) is Some && exists|i: int|
            0 <= i < parts_of(of).len() && double_typed(q, #[trigger] parts_of(of)[i]),
        _ => false,
    }
}

#[via_fn]
proof fn double_typed_ends(q: Asked, of: Expr) {
    lemma_parts_smaller(of);
}

/// Whether a list takes a factor of what is computed over to the number, as
/// `==` does: `d * 49 in (1)`.
pub open spec fn factor_taken_over(q: Asked, side: Expr, value: Expr) -> bool {
    let factored = match side.says {
        Says::Math(first, rest) => if rest@.len() == 1 && (rest@[0].0 is Multiply
            || rest@[0].0 is Divide) {
            Some((rest@[0].0, *first, rest@[0].1))
        } else {
            None
        },
        Says::Call { name, args, .. } => if args@.len() == 2 && (calc_of(name@) matches Some(calc)
            && (calc is Multiply || calc is Divide)) {
            Some((calc_of(name@)->0, args@[0], args@[1]))
        } else {
            None
        },
        _ => None,
    };
    match factored {
        Some((calc, first, next)) => {
            let of = if !names_a_field(next) {
                first
            } else {
                next
            };
            let by = if !names_a_field(next) {
                next
            } else {
                first
            };
            &&& !double_typed(q, value)
            &&& !names_a_field(next) || !names_a_field(first)
            &&& double_typed(q, of) && !double_typed(q, by)
            &&& (calc is Divide && !names_a_field(first)) || !(literal_in(by) matches Some(w)
                && is_zero_written(w))
        },
        None => false,
    }
}

/// Whether it is the number 0, with either sign.
pub open spec fn is_zero_written(of: Written) -> bool {
    match of {
        Written::Int(n) => n == 0,
        Written::Real(bits, _) => bits == 0 || bits == 0x8000_0000_0000_0000u64,
        _ => false,
    }
}

/// Whether a list reads a literal as another number than `==` does: rounded to
/// the whole number or the `float` that the computed value is.
pub open spec fn rounds_in_list(kind: Kind, of: Written) -> bool {
    match kind {
        Kind::Whole => of matches Written::Real(bits, _) && !same_number(
            Value::Int(half_up(bits)),
            Value::Real(bits),
        ),
        Kind::Float => (of is Int || of is Real) && {
            let bits = bits_of(itself(of));
            is_finite(to_float(bits)) && to_float(bits) != bits
        },
        Kind::Unknown => of matches Written::Real(bits, _) && (bits == 0x8000_0000_0000_0000u64
            || scaled(bits) as int % two_to(1074) as int != 0),
        Kind::Double => false,
    }
}

/// Whether a list with this literal finds another number of what a script computes
/// than `==` does, which rounds none and takes a sign and a factor over: `-x == 0.0`
/// is `x == -0.0`.
pub open spec fn another_in_a_list(q: Asked, side: Expr, value: Expr) -> bool {
    match literal_in(value) {
        Some(literal) => {
            let kind = number_kind(q, side);
            ||| side.says matches Says::Signed { minus, .. } && minus && is_zero_written(literal)
                && !(literal is Int && kind is Whole)
            ||| factor_taken_over(q, side, value)
            ||| rounds_in_list(kind, literal)
        },
        None => false,
    }
}

/// Whether a comparison is a box because another `==` may make a list of it.
pub open spec fn twice_box(q: Asked, whole: Expr, side: Expr, sign: Sign, other: Expr) -> bool {
    &&& !is_order(sign)
    &&& names_a_field(side) && !names_a_field(other)
    &&& !(literal_in(other) matches Some(Written::Null))
    &&& is_twice(whole, unplussed(side))
    &&& another_in_a_list(q, side, other)
}

/// Whether the literals of a list are one value.
pub open spec fn one_value(values: Seq<Expr>) -> bool {
    values.len() > 0 && forall|i: int|
        0 <= i < values.len() ==> literal_in(#[trigger] values[i]) is Some && literal_in(values[i])
            == literal_in(values[0])
}

/// Whether a list is a box in an `or`: `in` of one value makes `==` of it there.
pub open spec fn ored_box(q: Asked, whole: Expr, how: How, of: Expr, values: Seq<Expr>) -> bool {
    &&& how is In && !is_field(unplussed(of))
    &&& is_ored(whole) && one_value(values)
    &&& exists|i: int|
        0 <= i < values.len() && another_in_a_list(q, unplussed(of), #[trigger] values[i])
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

/// A `like` pattern that is one text: not empty, with no wildcard.
pub open spec fn exact(pattern: Text) -> bool {
    pattern.len() > 0 && !pattern.contains('*') && !pattern.contains('?')
}

/// Whether a list is false of a `null` that is planned, and else has no answer:
/// where Elasticsearch makes of it `== "text"` or "whether there is a value".
pub open spec fn false_of_null(how: How, among: Seq<Written>) -> bool {
    let all = |is: spec_fn(Text) -> bool|
        forall|i: int|
            0 <= i < among.len() ==> (#[trigger] among[i] matches Written::Text(p) && is(p));
    let some = |is: spec_fn(Text) -> bool|
        exists|i: int|
            0 <= i < among.len() && (#[trigger] among[i] matches Written::Text(p) && is(p));
    match how {
        How::In | How::InFold => false,
        How::Is | How::LikeFold => all(|p: Text| all_stars(p)),
        How::Like => all(|p: Text| all_stars(p) || exact(p)),
        // The expressions of a list are one expression.
        How::Regex => some(|p: Text| matches_all(p)) || (among.len() > 0 && (
        among[0] matches Written::Text(first) && one_text_in(first) is Some && all(
            |p: Text| one_text_in(p) == one_text_in(first),
        ))),
        How::RegexFold => some(|p: Text| matches_all(p)),
    }
}

// Rounding in a list: "one beside what a script computes is not [rounded], but
// in a list: there it is rounded to a `float` or a whole number where the
// computed value is one".
/// Whether what a script computes for it is a `float`: from `float` fields and
/// whole numbers alone.
pub open spec fn float_typed(q: Asked, of: Expr) -> bool
    decreases of,
{
    match of.says {
        Says::Field { name, .. } => holds_float(q, name@),
        Says::Signed { of: a, .. } => float_typed(q, *a),
        Says::Math(first, ops) => (float_typed(q, *first) || exists|i: int|
            0 <= i < ops@.len() && float_typed(q, (#[trigger] ops@[i]).1)) && (float_typed(
            q,
            *first,
        ) || whole(q, *first)) && forall|i: int|
            0 <= i < ops@.len() ==> float_typed(q, (#[trigger] ops@[i]).1) || whole(q, ops@[i].1),
        Says::Call { name, args, .. } => calc_of(name@) is Some && args@.len() == 2 && (float_typed(
            q,
            args@[0],
        ) || float_typed(q, args@[1])) && (float_typed(q, args@[0]) || whole(q, args@[0])) && (
        float_typed(q, args@[1]) || whole(q, args@[1])),
        _ => false,
    }
}

/// The whole number nearest to a double, halves up, as Java rounds.
pub open spec fn half_up(bits: u64) -> int {
    down(2 * scaled(bits) + two_to(1074), 2 * two_to(1074) as int)
}

/// A literal of a list, as it is compared with what `of` computes.
pub open spec fn rounded_to(q: Asked, of: Expr, w: Written) -> Written {
    if !(w is Int || w is Real) {
        w
    } else if float_typed(q, of) {
        written_of(held(itself(w), true))
    } else if whole(q, of) {
        match w {
            Written::Real(bits, _) => Written::Int(half_up(bits)),
            _ => w,
        }
    } else {
        w
    }
}

/// The same of each.
pub open spec fn all_rounded(q: Asked, of: Expr, among: Seq<Written>) -> Seq<Written> {
    among.map_values(|w: Written| rounded_to(q, of, w))
}

/// A list asked of a field: a sign before the field goes over to each literal,
/// "a literal beside such a field is rounded", and minus zero is found as by `==`.
pub open spec fn finds_in_field(
    q: Asked,
    how: How,
    field: Expr,
    turned: bool,
    among: Seq<Written>,
) -> bool {
    match field.says {
        Says::Field { name, .. } => {
            let v = value_of(q, name@);
            let doubles = type_in(q, field) is Double;
            let own = among.map_values(
                |w: Written|
                    {
                        let x = gone_over(turned, w);
                        if doubles && (x is Int || x is Real) {
                            written_of(held(itself(x), holds_float(q, name@)))
                        } else {
                            x
                        }
                    },
            );
            let minus = |w: Written|
                doubles && (w matches Written::Real(bits, _) && bits == 0x8000_0000_0000_0000u64);
            index_finds(q, how, v, own.filter(|w: Written| !minus(w))) || (exists|i: int|
                0 <= i < own.len() && minus(#[trigger] own[i])) && some_value(
                v,
                beside_minus_zero(Sign::Eq),
            )
        },
        _ => false,
    }
}

/// Whether what is looked for, which reads a mapped field, is among the
/// literals.
pub open spec fn finds(q: Asked, how: How, of: Expr, among: Seq<Written>) -> bool {
    match signed_field(bare(q, of)) {
        Some((field, turned)) => finds_in_field(q, how, field, turned, among),
        None => exists|picks: Seq<Value>| #[trigger]
            are_picks(q, reads(of), picks) && !(computed(q, of, picks) is Missing) && script_finds(
                q,
                how,
                computed(q, of, picks),
                all_rounded(q, of, among),
                false,
            ),
    }
}

/// Whether a list is a box: what only Elasticsearch says of `null` in a list, and of
/// values that are not of the operator's kind.
pub open spec fn boxed_list(q: Asked, whole: Expr, how: How, of: Expr, values: Seq<Expr>) -> bool
    decreases of, 1nat,
{
    let truths = forall|i: int|
        0 <= i < values.len() ==> (#[trigger] values[i]).says == Says::Bool(true);
    ||| !takes(how, values)
    ||| is_condition(of) && !settled(q, whole, of) && !(how is In && truths)
    ||| lists_null(values) && !(how is In) && !((how is Is || how is InFold) && !is_field(
        bare(q, of),
    ))
}

/// A list beside what is known when the query is planned: `v`.
pub open spec fn listed_constant(
    q: Asked,
    how: How,
    negated: bool,
    of: Expr,
    v: Value,
    values: Seq<Expr>,
) -> Option<bool> {
    let among = listed_literals(values);
    if v is Missing {
        if false_of_null(how, among) {
            Some(negated)
        } else {
            None
        }
    } else if script_finds(q, how, v, all_rounded(q, of, among), true) {
        Some(!negated)
    } else if lists_null(values) {
        // A constant that is not found beside a `null`.
        None
    } else {
        Some(negated)
    }
}

/// `a in (...)`, `a : "..."`, `like` and `regex`.
pub open spec fn listing(q: Asked, whole: Expr, c: Expr) -> Option<bool>
    decreases c, 1nat,
{
    match c.says {
        Says::Among { of, negated, how, values } => {
            if boxed_list(q, whole, how, *of, values@) {
                Some(asked(q, text_of_how(how, negated), c.at))
            } else if how is In && forall|i: int|
                0 <= i < values@.len() ==> (#[trigger] values@[i]).says is Null {
                // "With nothing else in it `not in` does not either."
                None
            } else if is_condition(*of) && !settled(q, whole, *of) {
                // `(a == 1) in (true)`.
                match answer(q, whole, *of) {
                    Some(holds) => Some(holds != negated),
                    None => None,
                }
            } else if !mapped_in(q, *of) {
                let v = if is_condition(*of) {
                    match answer(q, whole, *of) {
                        Some(holds) => Value::Bool(holds),
                        None => Value::Missing,
                    }
                } else {
                    constant(q, *of)
                };
                if ored_box(q, whole, how, *of, values@) && !(v is Missing) {
                    Some(asked(q, text_of_how(how, false), c.at) != negated)
                } else {
                    listed_constant(q, how, negated, *of, v, values@)
                }
            } else if ored_box(q, whole, how, *of, values@) {
                Some(asked(q, text_of_how(how, false), c.at) != negated)
            } else {
                Some(finds(q, how, *of, listed_literals(values@)) != negated)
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

/// Whether all arguments after the first are texts.
pub open spec fn texts_follow(args: Seq<Expr>) -> bool {
    forall|i: int| 1 <= i < args.len() ==> (#[trigger] args[i]).says is Text
}

/// The arguments a page allows: two, more for `cidrMatch`, whose networks are
/// texts after a field. What a predicate looks for elsewhere may be computed,
/// and a script reads it then.
pub open spec fn allowed(q: Asked, name: Text, args: Seq<Expr>) -> bool {
    &&& args.len() >= 2
    &&& name != "cidrMatch"@ ==> args.len() == 2
    &&& name == "cidrMatch"@ && is_field(bare(q, args[0])) ==> texts_follow(args)
}

/// Whether a network is one that only Elasticsearch reads, `fe80::1%eth0`.
pub open spec fn odd_network(args: Seq<Expr>) -> bool {
    exists|i: int|
        1 <= i < args.len() && ((#[trigger] args[i]).says matches Says::Text(t) && !is_address(
            own_address(t@),
        ))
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

/// A predicate that a script computes: of values known when the query is
/// planned, where null gives no answer, and else of what each event has.
pub open spec fn script_call(q: Asked, c: Expr) -> Option<bool> {
    match c.says {
        Says::Call { name, folded, args } => if !mapped_in(q, c) {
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
        _ => None,
    }
}

/// A call as a condition: `startsWith`, `endsWith`, `stringContains` or
/// `cidrMatch`; any other is no condition. A field beside texts is asked of the
/// index.
pub open spec fn call(q: Asked, c: Expr) -> Option<bool> {
    match c.says {
        Says::Call { name, folded, args } => if !is_predicate(name@) {
            Some(one(unread(q, c.at)) == Value::Bool(true))
        } else if !allowed(q, name@, args@) || name@ == "cidrMatch"@ && odd_network(args@) {
            Some(asked(q, text_of_call(name@, folded), c.at))
        } else {
            match bare(q, args@[0]).says {
                Says::Field { name: field, optional } => if optional && !is_mapped(q, field@) {
                    None
                } else if texts_follow(args@) {
                    Some(index_holds(q, name@, folded, value_of(q, field@), texts_after(args@)))
                } else {
                    script_call(q, c)
                },
                Says::Unnamed(_) => Some(asked(q, text_of_call(name@, folded), c.at)),
                _ => script_call(q, c),
            }
        },
        _ => None,
    }
}

// Conditions.
/// Whether Elasticsearch knows the value of a condition when it plans the query:
/// it reads no mapped field, or a part of an `and` or an `or` that it knows
/// decides it. `in` with nothing but `null` is `null`.
///
/// A comparison of a condition that reads a mapped field is not known so, also
/// where a part decides the condition. Elasticsearch 9.5.6, with `n` mapped and
/// `u` not: `not ((false and n > 0) == true and ?u > 1)` finds nothing, and
/// `not ((false and n > 0) == true or ?u > 1)` finds every event.
pub open spec fn settled(q: Asked, whole: Expr, c: Expr) -> bool
    decreases c, 0nat,
{
    match c.says {
        Says::And(parts) => {
            ||| exists|i: int|
                0 <= i < parts@.len() && settled(q, whole, #[trigger] parts@[i]) && answer(
                    q,
                    whole,
                    parts@[i],
                ) == Some(false)
            ||| forall|i: int| 0 <= i < parts@.len() ==> settled(q, whole, #[trigger] parts@[i])
        },
        Says::Or(parts) => {
            ||| exists|i: int|
                0 <= i < parts@.len() && settled(q, whole, #[trigger] parts@[i]) && answer(
                    q,
                    whole,
                    parts@[i],
                ) == Some(true)
            ||| forall|i: int| 0 <= i < parts@.len() ==> settled(q, whole, #[trigger] parts@[i])
        },
        Says::Not(a) => settled(q, whole, *a),
        Says::Among { of, how, values, .. } => {
            ||| !mapped_in(q, c)
            ||| how is In && !is_condition(*of) && forall|i: int|
                0 <= i < values@.len() ==> (#[trigger] values@[i]).says is Null
        },
        _ => !mapped_in(q, c),
    }
}

/// Whether a condition holds, and None where it "has no answer". `whole` is the
/// whole condition it stands in.
pub open spec fn answer(q: Asked, whole: Expr, c: Expr) -> Option<bool>
    decreases c, 2nat,
{
    match c.says {
        // "`and` with one has none", but what is `false` when planned decides.
        Says::And(parts) => if exists|i: int|
            0 <= i < parts@.len() && settled(q, whole, #[trigger] parts@[i]) && answer(
                q,
                whole,
                parts@[i],
            ) == Some(false) {
            Some(false)
        } else if exists|i: int|
            0 <= i < parts@.len() && answer(q, whole, #[trigger] parts@[i]) is None {
            None
        } else {
            Some(
                forall|i: int|
                    0 <= i < parts@.len() ==> answer(q, whole, #[trigger] parts@[i]) == Some(true),
            )
        },
        // "`or` leaves it out": it is left where all else is `false` when planned.
        Says::Or(parts) => if exists|i: int|
            0 <= i < parts@.len() && answer(q, whole, #[trigger] parts@[i]) == Some(true) {
            Some(true)
        } else if (exists|i: int|
            0 <= i < parts@.len() && answer(q, whole, #[trigger] parts@[i]) is None) && forall|
            i: int,
        |
            0 <= i < parts@.len() ==> answer(q, whole, #[trigger] parts@[i]) is None || settled(
                q,
                whole,
                parts@[i],
            ) {
            None
        } else {
            Some(false)
        },
        // "`not` of one has none."
        Says::Not(a) => match answer(q, whole, *a) {
            Some(holds) => Some(!holds),
            None => None,
        },
        Says::Compare(..) => comparison(q, whole, c),
        Says::Among { .. } => listing(q, whole, c),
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
        _ => Some(one(unread(q, c.at)) == Value::Bool(true)),
    }
}

} // verus!
