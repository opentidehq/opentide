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
#![cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes a method for each field of an enum, with no doc"
    )
)]
#[cfg(verus_keep_ghost)]
use super::constants::known_constant;
#[cfg(verus_keep_ghost)]
use super::values::{
    all_reads, all_stars, all_worked, are_picks, as_double, calc_of, computed,
    divides_by_a_literal, every_expression, index_finds, index_holds, is_below, is_field,
    is_numeric, is_whole, literal_in, names_a_field, needed, negated, number_written, one_text_in,
    patterns_in, reads, real_literal, run_from, run_reads, run_values, same_number, script_finds,
    script_holds, signed, some_argument_stops, some_names, stops, to_float, too_long, type_in,
    type_of_written, union_of, unsaid_regex, worked, zero_signed,
};
#[cfg(verus_keep_ghost)]
use super::{
    Asked, asked, is_float, is_mapped, is_scaled, kind, open_name, read_as, unread, value_of,
};
#[cfg(verus_keep_ghost)]
use crate::esql::value::Ty;
#[cfg(verus_keep_ghost)]
use crate::index::Order;
#[cfg(verus_keep_ghost)]
use crate::indexed::{
    Stands, Written, beside, compared, is_address, is_literal, is_ranged, itself, number_in,
    own_address, sign_of, some_value,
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
use opentide_semantics::canonical::{by_units, utf16};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Op;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{
    Operation, arithmetic, divide, down, is_finite, nearest, real_value,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one, scaled, two_to};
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

/// Whether Elasticsearch plans it as `null`: the word, or arithmetic on it.
/// `n == null + 1` finds what `n == null` finds.
pub open spec fn planned_null(of: Expr) -> bool
    decreases of,
    via planned_null_ends
{
    match of.says {
        Says::Null => true,
        Says::Signed { .. } | Says::Math(..) => exists|i: int|
            0 <= i < parts_of(of).len() && planned_null(#[trigger] parts_of(of)[i]),
        Says::Call { name, .. } => is_arithmetic(name@) && exists|i: int|
            0 <= i < parts_of(of).len() && planned_null(#[trigger] parts_of(of)[i]),
        _ => false,
    }
}

#[via_fn]
proof fn planned_null_ends(of: Expr) {
    lemma_parts_smaller(of);
}

/// Whether both types are known and only one is of numbers, of texts or of truth
/// values.
pub open spec fn of_other_kinds(a: Ty, b: Ty) -> bool {
    let number = |ty: Ty| ty is Int || ty is Long || ty is Double;
    &&& !(a is Unknown) && !(b is Unknown)
    &&& !(number(a) && number(b) || a is Text && b is Text || a is Bool && b is Bool)
}

/// Where a computed constant may be no value, or another one than a script
/// computes: at `indexOf`, which gives `null` for a text that is not there
/// (`n == indexOf("abc", "z")` finds where `n` has no value, measured), and at a
/// number of 2^24 or more, which a `float` rounds (`f == 16777216 + 1` finds
/// 16777216) and past which a `double` may be infinite (`d < 1e308 * 10` finds
/// each `d`). Whole numbers that are computed past an `int` fail the query
/// (`60 * 1000000000`, measured).
pub open spec fn unsure_constant() -> spec_fn(Expr) -> bool {
    |x: Expr|
        match x.says {
            Says::Call { name, .. } => name@ == "indexOf"@,
            Says::Number(text) => is_large(number_written(text@)),
            _ => false,
        }
}

/// Whether it is a number of 2^24 or more, or of -2^24 or less.
pub open spec fn is_large(of: Option<Written>) -> bool {
    match of {
        Some(Written::Int(n)) => n >= 16_777_216 || n <= -16_777_216,
        Some(Written::Real(bits, _)) => bits % 0x8000_0000_0000_0000u64 >= 0x4170_0000_0000_0000u64,
        _ => false,
    }
}

/// Where a field is that is not optional, or one without a name.
pub open spec fn sure_field() -> spec_fn(Expr) -> bool {
    |x: Expr|
        match x.says {
            Says::Field { optional, .. } => !optional,
            Says::Unnamed(_) => true,
            _ => false,
        }
}

/// Whether every field it reads is an optional place. Of an event that has none of them it is
/// a constant, and where no index has one Elasticsearch compares it when it plans the query:
/// `substring("abc", ?gone) != 1` finds nothing, and neither does `not (substring("abc",
/// ?gone) == 1)`, while `not (substring("abc", ?gone) > "b")` finds each event (measured).
pub open spec fn only_places(of: Expr) -> bool {
    names_a_field(of) && !anywhere(of, sure_field()) && forall|name: Text|
        !#[trigger] needed(of).contains(name)
}

/// What is computed beside another side that a script compares otherwise than
/// Elasticsearch, which makes a literal of what it has computed before it asks:
/// `n == concat("1")` finds 1, and `concat("a") != 1` finds nothing. So it is a
/// box where the two are of other kinds, and beside a `float`, which rounds a
/// literal, also where a whole number is computed: `f == 4096 * 4096 + 1` finds
/// 16777216, and the whole numbers a script computes past an `int` fail the query
/// (`f == 65536 * 65536`, measured). And where the constant is unsure. And where a
/// minus stands before a side and a text or a truth value beside it, also one the
/// query computes: Elasticsearch takes the sign over and fails the search (`-n ==
/// "1"`, `-n == true`, `-x == true` of a field of any type, `-n == concat("1")`,
/// measured; `+n == "1"` finds 1). And what reads fields only as places ([`only_places`]), and a
/// long run of constants, which a script goes through by name. And where what the query
/// computes is not known here, on either side ([`unknown_beside`], [`unknown_side`]).
pub open spec fn computed_beside(q: Asked, left: Expr, right: Expr) -> bool {
    ||| unknown_beside(q, left, right)
    ||| unknown_side(q, left) && !planned_null(right)
    ||| literal_in(right) is None && !planned_null(right) && anywhere(right, unsure_constant())
    ||| literal_in(right) is None && !planned_null(right) && (of_other_kinds(
        type_in(q, left),
        type_in(q, right),
    ) || signed_field(left) is Some && number_kind(q, left) is Float)
    ||| literal_in(left) is None && !names_a_field(left) && (literal_in(right) matches Some(w) && !(
    w is Null) && of_other_kinds(type_in(q, left), type_of_written(w)))
    ||| literal_in(left) is None && negated_side(left) && (planned(q, right) is Str || planned(
        q,
        right,
    ) is Bool)
    ||| unsaid_beside(q, left, right)
    ||| copied_beside(left, right)
    ||| only_places(left) && !planned_null(right)
    ||| literal_in(left) is None && !names_a_field(left) && names_on_the_way(left) && !planned_null(
        right,
    )
}

/// Whether a side is beside a constant that is computed and not known here
/// ([`known_constant`]), or, computed itself, beside one of 2^53 or more ([`unsaid`]), or a
/// field whose type nobody gave beside a number that a `float` may round ([`may_round`]).
pub open spec fn unknown_beside(q: Asked, left: Expr, right: Expr) -> bool {
    &&& literal_in(right) is None && !planned_null(right)
    &&& !known_constant(q, right) || signed_field(bare(q, left)) is None && past_doubles(
        planned(q, right),
    ) || may_round(q, left, planned(q, right))
}

/// Whether a side is a constant that the query computes and that is not known here, but no
/// `null`: past the greatest `double` it is infinite for Java (`1e200 * 1e200 > 5` finds every
/// event) and none for a script, and past an `int` the search fails (`65536 * 65536 > 5`), as
/// it does at `concat~("a")` (measured). One that writes `null` comes to it: `length(null) ==
/// null` finds every event (measured).
pub open spec fn unknown_side(q: Asked, of: Expr) -> bool {
    &&& literal_in(of) is None && !names_a_field(of)
    &&& !has_null(of) && !known_constant(q, of)
}

/// Whether a field whose type nobody gave is beside a whole number of 2^24 or more, or one
/// that is not whole and that no `float` is, which the index rounds where the field is a
/// `float`: `x == 4096 * 4096 + 1` finds 16777216 there, and `x == 0.1 + 0.2` finds 0.3
/// (measured).
pub open spec fn may_round(q: Asked, left: Expr, v: Value) -> bool {
    &&& signed_field(left) matches Some((field, _)) && number_kind(q, field) is Unknown
    &&& match v {
        Value::Int(n) => !(-0x100_0000 < n < 0x100_0000),
        Value::Real(bits) => to_float(bits) != bits,
        _ => false,
    }
}

/// Whether a number is so large that it stands otherwise beside a whole number when both
/// are read as doubles.
pub open spec fn past_doubles(v: Value) -> bool {
    is_numeric(v) && past_whole(bits_of(v))
}

/// Whether what Elasticsearch asks of a side beside a number is not said here: where a
/// factor goes over to the number and what comes of that is not followed, and where a
/// script's value stands beside a number of 2^53 or more in the end. Elasticsearch compares
/// two whole numbers as such and any other two as doubles, so of `n` = 9007199254740993
/// `n % 9007199254740999 == 9007199254740992.0` holds and `n % 9007199254740999 ==
/// 9007199254740992` does not (measured). The module compares all numbers exactly, and an
/// event may write a whole number for a `double`. Below 2^53 both give the same.
pub open spec fn unsaid(q: Asked, side: Expr, double: bool, v: Value) -> bool
    decreases side,
    via unsaid_ends
{
    match side.says {
        Says::Signed { minus, of } => unsaid(
            q,
            *of,
            double,
            if minus {
                negated(v)
            } else {
                v
            },
        ),
        _ => match step_of(q, side, double, whole_of(v)) {
            Step::Stays => !(side.says is Field) && past_doubles(v),
            Step::Asked => true,
            Step::Moves(of, k, divides) => !(solved(divides, v, k) is Real) || unsaid(
                q,
                of,
                double,
                solved(divides, v, k),
            ),
        },
    }
}

#[via_fn]
proof fn unsaid_ends(q: Asked, side: Expr, double: bool, v: Value) {
    lemma_parts_smaller(side);
    if !(side.says is Signed) {
        if step_of(q, side, double, whole_of(v)) matches Step::Moves(of, _, _) {
            lemma_step_smaller(q, side, double, whole_of(v));
        }
    }
}

/// The same of what is computed beside a number the query writes. Elasticsearch works out a
/// side that reads no field before anything goes over to the number, so the number is the one
/// it writes: `-(-4503599627370496.0 * 4) == 18014398509481985` finds every event (measured).
pub open spec fn unsaid_beside(q: Asked, left: Expr, right: Expr) -> bool {
    literal_in(left) is None && (literal_in(right) matches Some(w) && (w is Int || w is Real)
        && if names_a_field(left) {
        unsaid(q, left, double_typed(q, right), itself(w))
    } else {
        past_doubles(itself(w))
    })
}

/// Whether it is a field, also under a sign or `string()`.
pub open spec fn copies_a_field(of: Expr) -> bool
    decreases of,
{
    match of.says {
        Says::Field { .. } => true,
        Says::Signed { of: a, .. } => copies_a_field(*a),
        Says::Call { name, args, .. } => name@ == "string"@ && args@.len() == 1 && copies_a_field(
            args@[0],
        ),
        _ => false,
    }
}

/// Whether `string()` of a field is beside a number or a truth value: Elasticsearch asks
/// the field itself, where it holds texts, so `string(s) == 1` finds "1" (measured).
pub open spec fn copied_beside(left: Expr, right: Expr) -> bool {
    copies_a_field(left) && signed_field(left) is None && (literal_in(right) matches Some(w) && (
    w is Int || w is Real || w is Bool))
}

/// Whether a minus stands before it, with or without a plus between.
pub open spec fn negated_side(of: Expr) -> bool
    decreases of,
{
    match of.says {
        Says::Signed { minus, of: a } => minus || negated_side(*a),
        _ => false,
    }
}

/// Whether a field whose type nobody gave is beside minus zero, also after a sign
/// has gone over to the number, and also one the query computes: its mapping says
/// which number that is there, so it is a box. Of `x` = 1, 0 and -1, `-x == 1.5 -
/// 1.5` and `x == 0.0 * -1` find 0 where `x` is a `long` and nothing where it is a
/// `double` (measured).
pub open spec fn minus_zero_unknown(q: Asked, left: Expr, right: Expr) -> bool {
    signed_field(left) matches Some((field, turned)) && number_kind(q, field) is Unknown && (
    match gone_over(turned, written_in(q, right)) {
        Written::Real(bits, _) => bits == 0x8000_0000_0000_0000u64,
        Written::Text(text) => is_text_of_minus_zero(text),
        _ => false,
    })
}

/// Whether Java reads a text as minus zero (`"-0.0"`, `"-0"`, `"-1e-400"`). Beside a field
/// that is a `double` it is that, beside a `long` it is 0, and beside a `keyword` it is the
/// text: `x == "-0"` finds 0 only where `x` is a `long` (measured).
pub open spec fn is_text_of_minus_zero(text: Text) -> bool {
    match number_in(text) {
        Some(Value::Int(n)) => n == 0 && text.len() > 0 && text[0] == '-',
        Some(Value::Real(bits)) => bits == 0x8000_0000_0000_0000u64,
        _ => false,
    }
}

/// The literal a side is, or that its constant is.
pub open spec fn written_in(q: Asked, of: Expr) -> Written {
    match literal_in(of) {
        Some(w) => w,
        None => written_of(planned(q, of)),
    }
}

/// Whether a text has a character of U+E000 or above.
pub open spec fn high_text(t: Text) -> bool {
    exists|i: int| 0 <= i < t.len() && (#[trigger] t[i]) as int >= 0xE000
}

/// Whether a side that names no field is a text with such a character, as it is
/// written or as the query computes it.
pub open spec fn high_constant(q: Asked, of: Expr) -> bool {
    !names_a_field(of) && (planned(q, of) matches Value::Str(t) && high_text(t))
}

/// An order of texts that a script or the planner asks in Java's order, where that
/// may not be the order of code points: a box. The two orders part only where, at
/// the first place two texts differ, one has a character past U+FFFF and the other
/// one of U+E000-U+FFFF, so only where the constant beside the script has a character of
/// U+E000 or above: a text without one stands the same to every other in both.
/// Two literals are known when the query is planned ([`units_ordered`]), and a field
/// beside a constant is asked of the index, in the order of code points (`s >=
/// concat("😀")` finds `😀` alone, measured). Opaque, as [`units_ordered`].
#[verifier::opaque]
pub open spec fn unsure_text_order(q: Asked, left: Expr, sign: Sign, right: Expr) -> bool {
    &&& is_order(sign)
    &&& !planned_null(right)
    &&& !(literal_in(left) is Some && literal_in(right) is Some)
    &&& high_constant(q, right) && signed_field(bare(q, left)) is None
}

/// Whether it is the number 0 of a `double`, with either sign.
pub open spec fn is_real_zero(v: Value) -> bool {
    v matches Value::Real(bits) && (bits == 0 || bits == 0x8000_0000_0000_0000u64)
}

/// Whether a minus stands before what may be a whole number that a script computes, beside
/// 0.0 or -0.0. Elasticsearch takes the minus over to the zero and tells the two apart: of an
/// empty text, `-length(s) == 0.0` asks `length(s) == -0.0` and finds none, and
/// `-length(s) == -0.0` finds it (measured). As it is written, `-0` is 0.
pub open spec fn zero_turned(q: Asked, left: Expr, right: Expr) -> bool {
    &&& negated_side(left) && signed_field(left) is None
    &&& may_be_whole(number_kind(q, left))
    &&& is_real_zero(planned(q, right))
}

/// Whether Elasticsearch may solve a side for what is multiplied in it beside a text, a
/// truth value or a number the query does not write as a whole one, or takes a minus over
/// to a zero ([`zero_turned`]). It is a box, also where no index has the field.
pub open spec fn asked_beside(q: Asked, left: Expr, right: Expr) -> bool {
    &&& names_a_field(left) && !planned_null(right)
    &&& !(literal_in(right) matches Some(w) && w is Int)
    &&& asks_under(q, left, right) || zero_turned(q, left, right)
}

/// Whether a whole number may be 2^53 or further from 0, so that Java rounds it where it
/// computes with a `double`: not what a query writes smaller, nor a length or a place.
pub open spec fn may_be_wide(q: Asked, of: Expr) -> bool {
    &&& number_kind(q, of) is Whole || number_kind(q, of) is Unknown
    &&& !(of.says matches Says::Call { name, .. } && (name@ == "length"@ || name@ == "indexOf"@))
    &&& literal_in(of) matches Some(w) ==> past_doubles(itself(w))
}

/// Whether it is a number for Java that is no whole one.
pub open spec fn is_a_double(q: Asked, of: Expr) -> bool {
    number_kind(q, of) is Double || number_kind(q, of) is Float
}

/// Whether it is `indexOf` of constants, which may find nothing.
pub open spec fn constant_place(of: Expr) -> bool {
    of.says matches Says::Call { name, .. } && name@ == "indexOf"@ && !names_a_field(of)
}

/// What Java works out otherwise than the module, which is a box.
/// - Java rounds a whole number to a `double` before it computes with one: of `n` =
///   9007199254740993 `n % 2.0 == 1` finds nothing and `n - 9007199254740992.0 == 0` finds it.
/// - `number()` of the text "-0.0" is minus zero, which a box of the module does not hold:
///   `number(s) == 0` does not find it.
/// - Of `n + indexOf("a", "b") <= 4`, where the place is none, it finds every event with an
///   `n`.
/// - `concat~` and `string~` fail the search. (`string~` of a text field is read as the field,
///   as `string` is: [`bare`].) All measured.
pub open spec fn unlike_java(q: Asked, of: Expr) -> bool {
    ||| constant_place(of)
    ||| of.says matches Says::Call { name, .. } && name@ == "number"@
    ||| of.says matches Says::Call { name, folded, .. } && folded && (name@ == "concat"@ || name@
        == "string"@) && !(bare(q, of).says is Field)
    ||| is_run(of) && exists|i: int, j: int|
        #![trigger parts_of(of)[i], parts_of(of)[j]]
        0 <= i < parts_of(of).len() && 0 <= j < parts_of(of).len() && is_a_double(
            q,
            parts_of(of)[i],
        ) && may_be_wide(q, parts_of(of)[j])
}

/// A field the index holds as a `scaled_float`, or arithmetic that Java does otherwise.
pub open spec fn scaled_field(q: Asked) -> spec_fn(Expr) -> bool {
    |x: Expr|
        match x.says {
            Says::Field { name, .. } => is_scaled(read_as(q.renamed, name@), q.ecs),
            _ => unlike_java(q, x),
        }
}

/// What reads a `scaled_float` beside anything but `null` is a box: the index rounds
/// the number to the field's scaling factor, which is the index's, and a script
/// reads the value so rounded. With a factor of 1000 and the values 0 and 0.5,
/// `host.cpu.usage == 0.0004` finds 0, `host.cpu.usage < 0.0004` finds 0, and
/// `host.cpu.usage == -0.0` finds 0, where a `double` finds none (measured).
/// Opaque: a proof that meets a `scaled_float` reveals it.
#[verifier::opaque]
pub open spec fn scaled_beside(q: Asked, left: Expr, right: Expr) -> bool {
    ||| anywhere(left, scaled_field(q)) && !planned_null(right)
    ||| anywhere(right, scaled_field(q)) && !planned_null(right)
}

/// Whether it is a run of arithmetic, or a function that is one.
pub open spec fn is_run(of: Expr) -> bool {
    match of.says {
        Says::Math(..) => true,
        Says::Call { name, .. } => is_arithmetic(name@),
        _ => false,
    }
}

/// Where the parts that are runs of arithmetic are.
pub open spec fn runs() -> spec_fn(Expr) -> bool {
    |x: Expr| is_run(x)
}

/// Whether it has arithmetic, and a `null` anywhere in it: `concat(null, n + 1)`
/// is such a side too.
pub open spec fn run_with_null(of: Expr) -> bool {
    anywhere(of, runs()) && has_null(of)
}

/// Whether it reads fields of two names.
pub open spec fn two_names(of: Expr) -> bool {
    exists|a: Text, b: Text|
        a != b && #[trigger] anywhere(of, named_by(a)) && #[trigger] anywhere(of, named_by(b))
}

/// Where the field of a name is.
pub open spec fn named_by(name: Text) -> spec_fn(Expr) -> bool {
    |x: Expr| x.says matches Says::Field { name: of, .. } && of@ == name
}

/// Whether it has arithmetic and no `null`, and reads an optional field beside
/// another one.
pub open spec fn optional_among(of: Expr) -> bool {
    &&& anywhere(of, runs()) && !has_null(of) && two_names(of)
    &&& anywhere(of, optionals())
}

/// Where the optional fields are.
pub open spec fn optionals() -> spec_fn(Expr) -> bool {
    |x: Expr| x.says matches Says::Field { optional, .. } && optional
}

/// Whether it has a run of arithmetic with "an optional field beside another
/// field, where no index has the optional one".
pub open spec fn optional_beside(q: Asked, of: Expr) -> bool {
    &&& anywhere(of, |x: Expr| is_run(x) && unmapped_in(q, x) && mapped_in(q, x))
    &&& two_names(of)
}

/// Whether it is `null`, or only a remainder of it, without a field or with one:
/// it is in no order, and false of a field an index has.
pub open spec fn unordered(side: Expr, sign: Sign) -> bool {
    is_order(sign) && planned_null(side) && (is_remainder(side) || !names_a_field(side))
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
/// it names one, for "a function of a missing value gives null", but where the
/// value is only a place, at any depth, which "reads as a default".
/// `length(substring("abc", ?gone)) == 3` holds (measured). One that names no
/// field is computed when the query is planned: no script stops it.
pub open spec fn constant(q: Asked, of: Expr) -> Value {
    if of.says is Null {
        Value::Missing
    } else {
        let none = Seq::new(reads(of).len(), |i: int| Value::Missing);
        match literal_in(of) {
            Some(w) => itself(w),
            None => {
                let v = if !names_a_field(of) && stops(q, of, none, false) {
                    worked(q, of, none)
                } else {
                    computed(q, of, none)
                };
                if there(v) {
                    v
                } else {
                    Value::Missing
                }
            },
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

/// Whether two texts stand as an order says in Java's order, "by their UTF-16
/// code units" (`String.compareTo`). A script and the planner compare texts so,
/// and a character past U+FFFF, whose first unit is in U+D800-U+DBFF, comes
/// before one in U+E000-U+FFFF: `"😀" < "｡"` holds, and `concat(s) < "\uE000"`
/// finds `😀` and `𐀀` (measured). The index orders a field's values by code
/// point instead: `s < "\uE000"` finds neither (measured; `of_index`). Opaque:
/// a proof that orders texts reveals it, and no other proof pays for `utf16`.
#[verifier::opaque]
pub open spec fn units_ordered(order: Order, a: Text, b: Text) -> bool {
    let stands = by_units(utf16(a), utf16(b));
    match order {
        Order::Lt => stands is Before,
        Order::Le => !(stands is After),
        Order::Gt => stands is After,
        Order::Ge => !(stands is Before),
    }
}

/// The same of an order, as a script or the planner has it: `false` comes before
/// `true`, and texts are in UTF-16 order ([`units_ordered`]).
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
        (Value::Str(x), Value::Str(y)) => units_ordered(order, x, y),
        _ => if is_numeric(a) && is_numeric(b) {
            places(order, as_double(a), as_double(b))
        } else if a is Time && b is Time {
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
    is_float(read_as(q.renamed, name), q.ecs) && kind(read_as(q.renamed, name), q.ecs) is Double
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

/// Whether a double is 2^53 or further from 0, where not every whole number is one.
pub open spec fn past_whole(bits: u64) -> bool {
    bits % 0x8000_0000_0000_0000u64 >= 0x4340_0000_0000_0000u64
}

/// The float nearest to the number a text writes, as a double: what Java's
/// `Float.parseFloat` gives, which rounds once. A format.
pub uninterp spec fn float_in(text: Text) -> Option<u64>;

/// A number beside a field of doubles, or in a list a script computes floats for:
/// the nearest `float`, or past 2^53 the nearest double. One that stays what it
/// is is left as it is written.
pub open spec fn as_float(w: Written) -> Written {
    let x = bits_of(itself(w));
    let near = to_float(x);
    if (w is Int || w is Real) && is_finite(near) && (near != x || past_whole(x)) {
        real_literal(near)
    } else {
        w
    }
}

/// The same beside a `double`.
pub open spec fn as_double_of(w: Written) -> Written {
    let x = bits_of(itself(w));
    if (w is Int || w is Real) && past_whole(x) {
        real_literal(x)
    } else {
        w
    }
}

/// A literal as a field of a kind is asked for it. A field of whole numbers has no
/// minus zero. Beside a `double` or a `float` a text is read as that type:
/// `d == "9007199254740993"` finds 9007199254740992, and `f == "16777217"` finds
/// 16777216. A text that Java reads as -0.0 beside a `double` is minus zero
/// (`d == "-0"` and `d == "-1e-400"` find no 0, measured).
pub open spec fn indexed_as(kind: Kind, w: Written) -> Written {
    match kind {
        Kind::Whole => if w matches Written::Real(bits, _) && (bits == 0 || bits
            == 0x8000_0000_0000_0000u64) {
            Written::Int(0)
        } else {
            w
        },
        Kind::Float => match w {
            Written::Text(text) => match (number_in(text), float_in(text)) {
                (Some(_), Some(bits)) if is_finite(bits) => real_literal(bits),
                _ => w,
            },
            _ => as_float(w),
        },
        Kind::Double => match w {
            Written::Text(text) => match number_in(text) {
                Some(Value::Int(n)) if past_whole(bits_of(Value::Int(n))) => real_literal(
                    bits_of(Value::Int(n)),
                ),
                Some(Value::Int(n)) if n == 0 && text.len() > 0 && text[0] == '-' => real_literal(
                    0x8000_0000_0000_0000u64,
                ),
                Some(Value::Real(bits)) if bits == 0x8000_0000_0000_0000u64 => real_literal(bits),
                _ => w,
            },
            _ => as_double_of(w),
        },
        Kind::Unknown => w,
    }
}

/// The kind a field of a type is of.
pub open spec fn field_kind(q: Asked, name: Text, ty: Ty) -> Kind {
    if ty is Double && holds_float(q, name) {
        Kind::Float
    } else {
        kind_of_type(ty)
    }
}

/// What a literal stands for beside a field.
pub open spec fn readings(q: Asked, name: Text, ty: Ty, literal: Written) -> Seq<Stands> {
    beside(indexed_as(field_kind(q, name, ty), literal), ty)
}

/// Minus zero as a double.
pub open spec fn minus_zero() -> Value {
    Value::Real(0x8000_0000_0000_0000u64)
}

/// Whether a field is beside minus zero as a sign says, by Java's order, in which it
/// is below 0. A field "is taken to hold no minus zero": one that an event has is read
/// as 0, where the index tells the two apart, since a module has one zero. So nothing is equal to minus zero, a number is below it where it is below 0,
/// and above it where it is not.
pub open spec fn beside_minus_zero(q: Asked, v: Value, sign: Sign) -> bool {
    match sign {
        Sign::Eq => false,
        Sign::Ne => true,
        Sign::Lt | Sign::Le => compared(
            q.env,
            q.own,
            opentide_semantics::module::Op::Lt,
            v,
            Value::Real(0u64),
        ),
        _ => compared(q.env, q.own, opentide_semantics::module::Op::Ge, v, Value::Real(0u64)),
    }
}

// A side beside a literal.
/// "What reads a field alone beside a literal" is asked of the index: "some value
/// of the field" meets it, and `!=` when none is equal.
pub open spec fn of_index(q: Asked, name: Text, ty: Ty, sign: Sign, literal: Written) -> bool {
    let v = value_of(q, name);
    let of = readings(q, name, ty, literal);
    let held = indexed_as(field_kind(q, name, ty), literal);
    if ty is Double && held is Real && itself(held) == minus_zero() {
        beside_minus_zero(q, v, sign)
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

/// Whether one computed value is as a sign says beside another.
pub open spec fn one_stands(q: Asked, x: Value, sign: Sign, v: Value) -> bool {
    &&& !(x is Missing)
    &&& if is_order(sign) {
        ordered(q, sign, x, v)
    } else {
        same(q, x, v)
    }
}

/// Whether what is computed is as a sign says beside another: where it is several values,
/// one of them.
pub open spec fn meets(q: Asked, x: Value, sign: Sign, v: Value) -> bool {
    exists|i: int|
        0 <= i < listed(one(x)).len() && one_stands(q, one(#[trigger] listed(one(x))[i]), sign, v)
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
            are_picks(q, reads(side), picks) && !there(computed(q, side, picks)),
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

/// Whether Elasticsearch moves what a number is divided into: also 0, and it
/// fails the query, `0 / d < null` (measured).
pub open spec fn moves_dividend(q: Asked, of: Expr, divides: bool) -> bool {
    moves_factor(q, of) || divides && constant(q, of) == Value::Int(0)
}

/// Whether `string()` stands over a field whose type nobody gave: whether it is a
/// text field decides, a box.
pub open spec fn unknown_under_string(q: Asked, of: Expr) -> bool
    decreases of,
{
    match of.says {
        Says::Field { name, .. } => kind(read_as(q.renamed, name@), q.ecs) is Unknown,
        Says::Signed { minus, of: a } => !minus && unknown_under_string(q, *a),
        Says::Call { name, args, .. } => name@ == "string"@ && args@.len() == 1
            && unknown_under_string(q, args@[0]),
        _ => false,
    }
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
            let under = bare(q, args@[0]);
            if unknown_under_string(q, args@[0]) {
                Nulled::Fails
            } else {
                match under.says {
                    Says::Field { name, .. } => if type_in(q, under) is Text {
                        Nulled::Asks(name@)
                    } else {
                        Nulled::Stays
                    },
                    _ => Nulled::Stays,
                }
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
                && if left {
                moves_factor(q, args@[1])
            } else {
                moves_dividend(q, args@[0], name@ == "divide"@)
            } {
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
            } else if n > 1 || moves_dividend(q, *first, op is Divide) {
                Nulled::Fails
            } else {
                Nulled::Stays
            }
        },
        _ => Nulled::Stays,
    }
}

/// Whether it is numbers alone: those the query writes beside no field, and
/// fields that are there and of a number type, through signs and one operator of
/// arithmetic at a time.
pub open spec fn plain_numbers(q: Asked, of: Expr) -> bool
    decreases of,
    via plain_numbers_ends
{
    if !names_a_field(of) {
        literal_in(of) matches Some(w) && (w is Int || w is Real)
    } else {
        match of.says {
            Says::Field { optional, .. } => !optional && (is_whole(type_in(q, of)) || type_in(
                q,
                of,
            ) is Double),
            Says::Signed { of: a, .. } => plain_numbers(q, *a),
            Says::Math(_, ops) => ops@.len() == 1 && forall|i: int|
                0 <= i < parts_of(of).len() ==> plain_numbers(q, #[trigger] parts_of(of)[i]),
            Says::Call { name, args, .. } => calc_of(name@) is Some && args@.len() == 2 && forall|
                i: int,
            |
                0 <= i < parts_of(of).len() ==> plain_numbers(q, #[trigger] parts_of(of)[i]),
            _ => false,
        }
    }
}

#[via_fn]
proof fn plain_numbers_ends(q: Asked, of: Expr) {
    lemma_parts_smaller(of);
}

/// Whether there is arithmetic in it.
pub open spec fn has_run(of: Expr) -> bool {
    anywhere(of, |x: Expr| is_run(x))
}

/// Whether arithmetic over a field is in it whose numbers the query and the
/// types do not give. A remainder is not solved, whatever its numbers are.
pub open spec fn unsure_sum(q: Asked, of: Expr) -> bool {
    &&& names_a_field(of) && has_run(of)
    &&& !(is_remainder(of) && parts_of(of).len() > 1)
    &&& !plain_numbers(q, of)
}

/// An order with `null` that is a box: of such arithmetic, where whole numbers go
/// to the other side and others do not, and of what Elasticsearch fails on.
pub open spec fn unsure_order(q: Asked, left: Expr, sign: Sign, right: Expr) -> bool {
    &&& is_order(sign) && planned_null(right) && !names_a_field(right) && names_a_field(left)
    &&& unsure_sum(q, left) || nulled(q, left) is Fails
}

// A `double` times or divided by a whole number.
/// Whether it is, under its signs, a product or quotient, which Elasticsearch may
/// solve for what is multiplied.
pub open spec fn is_product(of: Expr) -> bool
    decreases of,
{
    match of.says {
        Says::Signed { of: a, .. } => is_product(*a),
        _ => product(of) is Some || long_run(of),
    }
}

/// Whether what is under the signs may be solved beside a number the query does
/// not write as one.
pub open spec fn asks_under(q: Asked, side: Expr, other: Expr) -> bool
    decreases side,
{
    match side.says {
        Says::Signed { of: a, .. } => asks_under(q, *a, other),
        _ => factor_taken_over(q, side, other),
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

/// The sign after a factor has moved.
pub open spec fn turned_by(sign: Sign, k: int) -> Sign {
    if k < 0 {
        mirrored(sign)
    } else {
        sign
    }
}

/// The whole number a value is, where it is one.
pub open spec fn whole_of(v: Value) -> Option<int> {
    match v {
        Value::Int(n) => Some(n),
        _ => None,
    }
}

/// A side beside a whole number the query writes, as Elasticsearch asks it: a sign
/// and a factor move to the other side, from the outermost in. A box has the name
/// of the sign at its place.
pub open spec fn moved(q: Asked, at: ByteSpan, side: Expr, sign: Sign, v: Value) -> bool
    decreases side,
    via moved_ends
{
    match side.says {
        Says::Signed { minus, of } => if minus {
            moved(q, at, *of, mirrored(sign), negated(v))
        } else {
            moved(q, at, *of, sign, v)
        },
        _ => match step_of(q, side, false, whole_of(v)) {
            Step::Stays => plain(q, side, sign, written_of(v), v),
            Step::Asked => asked(q, text_of_sign(sign), at),
            Step::Moves(of, k, divides) => moved(
                q,
                at,
                of,
                turned_by(sign, k),
                solved(divides, v, k),
            ),
        },
    }
}

#[via_fn]
proof fn moved_ends(q: Asked, at: ByteSpan, side: Expr, sign: Sign, v: Value) {
    lemma_parts_smaller(side);
    if !(side.says is Signed) {
        if step_of(q, side, false, whole_of(v)) matches Step::Moves(of, _, _) {
            lemma_step_smaller(q, side, false, whole_of(v));
        }
    }
}

/// What a factor moves to is a part of the side.
pub proof fn lemma_step_smaller(q: Asked, side: Expr, double: bool, n: Option<int>)
    ensures
        step_of(q, side, double, n) matches Step::Moves(of, _, _) ==> is_smaller_than(of, side),
{
    lemma_parts_smaller(side);
    if step_of(q, side, double, n) matches Step::Moves(of, _, _) {
        match side.says {
            Says::Math(first, rest) => {
                assert(parts_of(side)[0] == *first);
                assert(parts_of(side)[1] == rest@[0].1);
            },
            Says::Call { args, .. } => {
                assert(parts_of(side)[0] == args@[0]);
                assert(parts_of(side)[1] == args@[1]);
            },
            _ => {},
        }
    }
}

// Comparisons.
/// What a comparison takes a side for: one that is planned as `null` and names no
/// field is it, `n == null + 1` as `n == null`.
pub open spec fn planned(q: Asked, of: Expr) -> Value {
    if planned_null(of) && !names_a_field(of) {
        Value::Missing
    } else {
        constant(q, of)
    }
}

/// A side that reads a mapped field, beside one that names none.
pub open spec fn beside_constant(
    q: Asked,
    at: ByteSpan,
    side: Expr,
    sign: Sign,
    other: Expr,
) -> bool {
    let v = planned(q, other);
    if v is Missing {
        // `null`, also one that is computed when the query is planned.
        match sign {
            Sign::Eq => absent(q, side),
            Sign::Ne => !absent(q, side),
            _ => match nulled(q, side) {
                Nulled::Asks(field) => there(value_of(q, field)),
                Nulled::Fails => asked(q, text_of_sign(sign), at),
                Nulled::Stays => false,
            },
        }
    } else {
        match literal_in(other) {
            Some(Written::Int(n)) => if is_product(side) {
                moved(q, at, side, sign, v)
            } else {
                plain(q, side, sign, Written::Int(n), v)
            },
            // Where a text, `true`, or "a number the query computes" is solved for, it is a
            // box ([`asked_beside`]).
            literal => plain(
                q,
                side,
                sign,
                match literal {
                    Some(w) => w,
                    None => written_of(v),
                },
                v,
            ),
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

/// What the query computes, or a side of fields that no index has, beside a literal that is
/// not `null`, or beside a constant that Elasticsearch has made one of. The two are of one
/// kind: where their types say otherwise it is a box ([`computed_beside`]). `null` is not
/// equal to the literal and is in no order with it.
pub open spec fn computed_constant(q: Asked, a: Value, sign: Sign, v: Value) -> Option<bool> {
    if is_order(sign) && a is Missing {
        None
    } else {
        match sign {
            Sign::Ne => Some(!meets(q, a, Sign::Eq, v)),
            _ => Some(meets(q, a, sign, v)),
        }
    }
}

/// Two sides that read no field an index has.
pub open spec fn both_constant(q: Asked, left: Expr, sign: Sign, right: Expr) -> Option<bool> {
    let (a, b) = (constant(q, left), planned(q, right));
    if literal_in(left) is None && !(b is Missing) {
        computed_constant(q, a, sign, b)
    } else {
        constants(q, a, sign, b)
    }
}

/// The comparisons of arithmetic with `null`, or with an optional field that no
/// index has beside another field, that are boxes. `== null` and `!= null` are
/// none; nor is an order where the side is `null` or only a remainder of it. An
/// order with `null` of arithmetic over an optional field beside another is one
/// too, wherever the field is, and so is any comparison of such arithmetic: the
/// planner solves it for the other field, and what comes of that is not followed.
/// A division or a function that may fail, beside `null`, is one too, `== null` and `!=
/// null` included.
pub open spec fn boxed_run(q: Asked, left: Expr, sign: Sign, right: Expr) -> bool {
    let plainly_null = !is_order(sign) && planned_null(right) && !names_a_field(right);
    ||| !plainly_null && !unordered(left, sign) && {
        ||| optional_beside(q, left)
        ||| optional_beside(q, right)
        ||| run_with_null(left)
        ||| optional_among(left)
    }
    ||| !unordered(left, sign) && planned_null(right) && anywhere(left, risky_division(q))
}

/// Whether a kind may be one of whole numbers: Java divides those and fails at 0, but not
/// a `float` or a `double`.
pub open spec fn may_be_whole(kind: Kind) -> bool {
    kind is Whole || kind is Unknown
}

/// Whether an operator of a run divides, or takes a remainder, by what the query does
/// not write as a number but 0, and that may be a whole number.
pub open spec fn is_risky_operator(q: Asked, op: (Calc, Expr)) -> bool {
    (op.0 is Divide || op.0 is Modulo) && !divides_by_a_literal(op.1) && may_be_whole(
        number_kind(q, op.1),
    )
}

/// Whether it divides, or takes a remainder, by what may be 0 and a whole number:
/// Elasticsearch fails the search where an event has the dividend and the divisor is 0,
/// also beside `null` (`n / 0 < null`, `n % 0 == null`, `n / m != null`, measured). It
/// does not where an operand is a `double`: `2.0 / event.risk_score < null` finds none.
pub open spec fn is_risky_division(q: Asked, of: Expr) -> bool {
    match of.says {
        Says::Math(_, ops) => exists|i: int|
            0 <= i < ops@.len() && is_risky_operator(q, #[trigger] ops@[i]),
        Says::Call { name, args, .. } => (name@ == "divide"@ || name@ == "modulo"@) && args@.len()
            == 2 && !divides_by_a_literal(args@[1]) && may_be_whole(number_kind(q, args@[1])),
        _ => false,
    }
}

/// Whether it is a function that fails the search for some texts: `number` of what is no
/// number, and `between` where the last right side stands before the end of the first left
/// one, which only a `greedy` one asks (`between(s, "a", "a", true) < null`, `number(s) <
/// null`, measured).
pub open spec fn is_risky_text(of: Expr) -> bool {
    of.says matches Says::Call { name, args, .. } && {
        ||| name@ == "number"@
        ||| name@ == "between"@ && args@.len() == 4 && literal_in(args@[3]) != Some(
            Written::Bool(false),
        )
    }
}

/// Where such a division or such a function is.
pub open spec fn risky_division(q: Asked) -> spec_fn(Expr) -> bool {
    |x: Expr| is_risky_division(q, x) || is_risky_text(x)
}

/// Whether it has a run of arithmetic that a script names on its way: one of more
/// than 8 operators and fewer than 32.
pub open spec fn names_on_the_way(of: Expr) -> bool {
    anywhere(of, |x: Expr| x.says matches Says::Math(_, ops) && 8 < ops@.len() < 32)
}

/// `== null` or `!= null` of such a run is a box. A script stops where the run
/// comes to `null` on the way, and Elasticsearch finds every event of
/// `null+1+1+1+1+1+1+1+1+1 == null` (measured). So is that of a constant that is not known
/// here ([`unknown_side`]): `1e200 * 1e200 == null` finds none, and a script has no value.
pub open spec fn named_beside_null(q: Asked, left: Expr, sign: Sign, right: Expr) -> bool {
    !is_order(sign) && {
        ||| planned_null(right) && !names_a_field(right) && (names_on_the_way(left) || unknown_side(
            q,
            left,
        ))
        ||| left.says is Null && names_a_field(right) && names_on_the_way(right)
    }
}

/// `a == b`, `a < b` and the like. "`5 < n` is `n > 5`": where the right side
/// alone names a field, the sides change places.
pub open spec fn comparison(q: Asked, whole: Expr, c: Expr) -> Option<bool>
    decreases c, 1nat,
{
    match c.says {
        Says::Compare(a, s, b) => if names_a_field(*b) && !names_a_field(*a) {
            sided(q, whole, c, *b, mirrored(s), *a)
        } else {
            sided(q, whole, c, *a, s, *b)
        },
        _ => None,
    }
}

/// The same with a field on the left, where one side alone names one.
pub open spec fn sided(
    q: Asked,
    whole: Expr,
    c: Expr,
    left: Expr,
    sign: Sign,
    right: Expr,
) -> Option<bool>
    decreases c, 0nat,
    when c.says matches Says::Compare(a, _, b) && (left == *a && right == *b || left == *b && right
    == *a)
{
    let name = text_of_sign(sign);
    if names_a_field(left) && names_a_field(right) || has_null(right) && !planned_null(right) {
        // Two fields, or a function of `null`, which may give `null` or a value.
        Some(asked(q, name, c.at))
    } else if is_condition(left) {
        of_condition(q, whole, c.at, left, sign, right)
    } else if is_condition(right) {
        of_condition(q, whole, c.at, right, mirrored(sign), left)
    } else {
        of_values(q, whole, c.at, left, sign, right)
    }
}

/// The same of two sides of which none is a condition, and not both name a field.
pub open spec fn of_values(
    q: Asked,
    whole: Expr,
    at: ByteSpan,
    left: Expr,
    sign: Sign,
    right: Expr,
) -> Option<bool> {
    if unordered(left, sign) {
        // False of a field an index has, and no answer else.
        if mapped_in(q, left) {
            Some(false)
        } else {
            None
        }
    } else if boxed_run(q, left, sign, right) || twice_box(q, whole, left, sign, right)
        || twice_box(q, whole, right, sign, left) || named_beside_null(q, left, sign, right)
        || computed_beside(q, left, right) || minus_zero_unknown(q, left, right)
        || unsure_text_order(q, left, sign, right) || asked_beside(q, left, right) || scaled_beside(
        q,
        left,
        right,
    ) || unsure_order(q, left, sign, right) {
        Some(asked(q, text_of_sign(sign), at))
    } else if mapped_in(q, left) {
        Some(beside_constant(q, at, left, sign, right))
    } else if mapped_in(q, right) {
        Some(beside_constant(q, at, right, mirrored(sign), left))
    } else {
        both_constant(q, left, sign, right)
    }
}

/// What a condition compares: the two sides, what is listed, the arguments.
pub open spec fn operands(c: Expr) -> Seq<Expr> {
    match c.says {
        Says::Compare(left, _, right) => seq![*left, *right],
        Says::Among { of, .. } => seq![*of],
        Says::Call { args, .. } => args@,
        _ => Seq::empty(),
    }
}

/// Whether a condition that is asked of an event is `null` as a value: a script
/// finds no value of what it compares.
pub open spec fn computes_null(q: Asked, c: Expr) -> bool {
    exists|i: int| 0 <= i < operands(c).len() && absent(q, #[trigger] operands(c)[i])
}

/// Whether a literal other than `null` is written there.
pub open spec fn is_written(of: Expr) -> bool {
    literal_in(of) matches Some(w) && !(w is Null)
}

/// What a script says `null` of only where it has no value: a literal, or what
/// names a field and neither compares nor joins.
pub open spec fn sure_operand(of: Expr) -> bool {
    is_written(of) || {
        &&& names_a_field(of) && !is_condition(of) && !names_on_the_way(of)
        &&& !has_null(of) && !anywhere(of, |x: Expr| x.says is Compare)
        &&& !anywhere(of, is_joined())
    }
}

/// Whether a script compares two sides without a `null` for their kinds:
/// `(process.pid == "1") == null` holds of every event (measured). So it does of
/// a field of a type that nobody gave, where that is another than the literal's.
pub open spec fn alike(q: Asked, a: Expr, b: Expr) -> bool {
    let s = type_in(q, a);
    let t = type_in(q, b);
    if s is Unknown || t is Unknown {
        false
    } else {
        ||| s == t
        ||| (is_whole(s) || s is Double) && (is_whole(t) || t is Double)
        ||| s is Ip && t is Text && is_written(b)
        ||| t is Ip && s is Text && is_written(a)
    }
}

/// An argument of a function of texts: a text, or a field that may hold one.
pub open spec fn texts_like(q: Asked, of: Expr) -> bool {
    &&& sure_operand(of)
    &&& if is_written(of) {
        literal_in(of) matches Some(w) && w is Text
    } else {
        type_in(q, of) is Text || type_in(q, of) is Unknown || type_in(q, of) is Ip
    }
}

/// A pattern that asks more than whether there is a value: `(s : "*") == null`
/// holds of no event (measured).
pub open spec fn plain_pattern(of: Expr) -> bool {
    literal_in(of) matches Some(Written::Text(p)) && !all_stars(p)
}

/// The conditions whose `== null` and `!= null` are followed: a comparison other
/// than `!=`, a list without `not`, and a function of texts, over operands whose
/// kinds agree. Of all else they are a box.
pub open spec fn sure_null(q: Asked, c: Expr) -> bool {
    match c.says {
        Says::Compare(left, sign, right) => !(sign is Ne) && sure_operand(*left) && sure_operand(
            *right,
        ) && alike(q, *left, *right),
        Says::Among { of, negated, how, values } => !negated && values@.len() > 0 && match how {
            How::In | How::InFold => sure_operand(*of) && forall|i: int|
                0 <= i < values@.len() ==> is_written(#[trigger] values@[i]) && alike(
                    q,
                    *of,
                    values@[i],
                ),
            How::Is | How::Like | How::LikeFold => texts_like(q, *of) && forall|i: int|
                0 <= i < values@.len() ==> plain_pattern(#[trigger] values@[i]),
            _ => false,
        },
        Says::Call { name, args, .. } => is_predicate(name@) && forall|i: int|
            0 <= i < args@.len() ==> texts_like(q, #[trigger] args@[i]),
        _ => false,
    }
}

/// A field that every index has to have.
pub open spec fn is_required() -> spec_fn(Expr) -> bool {
    |x: Expr|
        match x.says {
            Says::Field { optional, .. } => !optional,
            Says::Unnamed(_) => true,
            _ => false,
        }
}

/// Whether `== true` and `== false` of it are followed: an `and` with a part
/// that compares such a field, or what has no `and` in it.
pub open spec fn followed_truth(c: Expr) -> bool {
    match c.says {
        Says::And(parts) => exists|i: int|
            0 <= i < parts@.len() && ((#[trigger] parts@[i]).says is Compare
                || parts@[i].says is Call) && anywhere(parts@[i], is_required()),
        _ => !anywhere(c, |x: Expr| x.says is And),
    }
}

/// Whether it is `and`, `or` or `not`.
pub open spec fn is_joined() -> spec_fn(Expr) -> bool {
    |x: Expr| x.says is And || x.says is Or || x.says is Not
}

/// A condition compared with what is no field: "`(a == 1) == false`".
pub open spec fn of_condition(
    q: Asked,
    whole: Expr,
    at: ByteSpan,
    c: Expr,
    sign: Sign,
    other: Expr,
) -> Option<bool>
    decreases c, 3nat,
{
    let name = text_of_sign(sign);
    if is_condition(other) {
        Some(asked(q, name, at))
    } else {
        match other.says {
            Says::Null => if is_order(sign) {
                // No answer where it reads no field. Else it is a box: what
                // Elasticsearch answers goes by how the condition is written.
                if names_a_field(c) {
                    Some(asked(q, name, at))
                } else {
                    None
                }
            } else if !sure_null(q, c) {
                Some(asked(q, name, at))
            } else {
                let null = answer(q, whole, c) is None || (!settled(q, whole, c) && computes_null(
                    q,
                    c,
                ));
                Some(null == (sign is Eq))
            },
            // Booleans in order, one combination after another: a box.
            Says::Bool(is) => if is_order(sign) || !followed_truth(c) {
                Some(asked(q, name, at))
            } else {
                match answer(q, whole, c) {
                    Some(holds) => Some((holds == is) == (sign is Eq)),
                    // What is planned as `null` is not `true` and not `false`;
                    // what has no answer only because a part of it is, has none
                    // here, and only an `and` is such a thing.
                    None => if settled(q, whole, c) || !(c.says is And) {
                        Some(sign is Ne)
                    } else {
                        None
                    },
                }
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
    /// A whole number: an `int` or a `long`.
    Whole,
    /// A number of a `float` field, or computed from one and no `double`.
    Float,
    /// A `double`.
    Double,
    /// The mapping of a field would say.
    Unknown,
}

/// The kind of number a value of a type is; other types leave it unknown.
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

/// What Elasticsearch does with a comparison of a number with what `*` or `/`
/// computes from a field.
pub ghost enum Step {
    /// It compares what is computed.
    Stays,
    /// Only Elasticsearch says: a box.
    Asked,
    /// It compares this instead, the factor moved to the other side, and whether
    /// that one divided.
    Moves(Expr, int, bool),
}

/// The operands of one `*` or `/`, and whether it divides.
pub open spec fn product(of: Expr) -> Option<(bool, Expr, Expr)> {
    match of.says {
        Says::Math(first, rest) => if rest@.len() == 1 && (rest@[0].0 is Multiply
            || rest@[0].0 is Divide) {
            Some((rest@[0].0 is Divide, *first, rest@[0].1))
        } else {
            None
        },
        Says::Call { name, args, .. } => if args@.len() == 2 && (name@ == "multiply"@ || name@
            == "divide"@) {
            Some((name@ == "divide"@, args@[0], args@[1]))
        } else {
            None
        },
        _ => None,
    }
}

/// Whether it is a run of more operators than one that ends in `*` or `/`.
pub open spec fn long_run(of: Expr) -> bool {
    of.says matches Says::Math(_, ops) && ops@.len() > 1 && (ops@.last().0 is Multiply
        || ops@.last().0 is Divide)
}

/// Whether it is 1, 2, 4 and so on.
pub open spec fn is_power_of_two(k: int) -> bool
    decreases k,
{
    k == 1 || k > 1 && k % 2 == 0 && is_power_of_two(k / 2)
}

/// Whether a factor `k` beside the number `n` rounds no number: what is computed
/// and what is solved for are then the same. 1, 2, 4 and so on round none, and
/// neither does any factor of what is compared with 0.
pub open spec fn rounds_nothing(divides: bool, k: int, n: int) -> bool {
    is_power_of_two(
        if k < 0 {
            -k
        } else {
            k
        },
    ) && (divides ==> n != 0) || !divides && n == 0 && k != 0
}

/// One `*` or `/` beside a value that is the whole number `n`, where it is one, and
/// that the query writes or computes as no whole one where `double` says so: "`d *
/// 49 == 1` ... it asks as `d == 1.0 / 49`". "A number that is not whole is not
/// taken over", and two sides that both name a field are computed. Of a field
/// whose type nobody gave it is not known whether Elasticsearch moves the factor,
/// so it is a box, but where that gives the same.
pub open spec fn one_step(
    q: Asked,
    divides: bool,
    first: Expr,
    next: Expr,
    double: bool,
    n: Option<int>,
) -> Step {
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
    if double || names_a_field(next) && names_a_field(first) || double_typed(q, by)
        || !double_typed(q, of) && !(number_kind(q, of) is Unknown) {
        Step::Stays
    } else if divides && !names_a_field(first) {
        // "A divisor that names the field."
        Step::Asked
    } else if literal_in(by) matches Some(w) && is_zero_written(w) {
        Step::Stays
    } else {
        match (literal_in(by), n) {
            (Some(Written::Int(k)), Some(n)) => if double_typed(q, of) {
                Step::Moves(of, k, divides)
            } else if rounds_nothing(divides, k, n) {
                Step::Stays
            } else {
                Step::Asked
            },
            // "A number the query computes and does not write": a box.
            _ => Step::Asked,
        }
    }
}

/// Whether the first `len` operators of a run give what Elasticsearch gives when
/// they are computed. It takes factors over from the end of a run, and stops at a
/// sum, a zero, a number that is not whole, or two sides that both name a field:
/// `d * d * 49 == 1` asks as `d * d == 1.0 / 49`, `d * 49 * d == 1` and `d * 49 *
/// 1.0 == 1` are computed.
pub open spec fn run_stays(
    q: Asked,
    first: Expr,
    ops: Seq<(Calc, Expr)>,
    n: Option<int>,
    len: nat,
) -> bool
    decreases len,
{
    if len == 0 || len > ops.len() {
        true
    } else {
        let (op, next) = ops[len - 1];
        if !(op is Multiply || op is Divide) {
            true
        } else if names_a_field(next) {
            names_a_field(first) || (exists|i: int|
                0 <= i < len - 1 && names_a_field((#[trigger] ops[i]).1)) || len == 1
                && op is Multiply && (whole_in(first) matches Some(k) && n matches Some(n)
                && rounds_nothing(false, k, n))
        } else if double_typed(q, next) || (literal_in(next) matches Some(w) && is_zero_written(
            w,
        )) {
            true
        } else {
            &&& whole_in(next) matches Some(k)
            &&& n matches Some(value)
            &&& rounds_nothing(op is Divide, k, value)
            &&& run_stays(q, first, ops, n, (len - 1) as nat)
        }
    }
}

/// The same of a side. A run of more operators is not followed: it is a box
/// where computing it may give another answer.
pub open spec fn step_of(q: Asked, side: Expr, double: bool, n: Option<int>) -> Step {
    match product(side) {
        Some((divides, first, next)) => one_step(q, divides, first, next, double, n),
        None => match side.says {
            Says::Math(first, ops) => if long_run(side) && !double && !(number_kind(
                q,
                side,
            ) is Whole) && !run_stays(q, *first, ops@, n, ops@.len()) {
                Step::Asked
            } else {
                Step::Stays
            },
            _ => Step::Stays,
        },
    }
}

/// The whole number a query writes, where it writes one.
pub open spec fn whole_in(of: Expr) -> Option<int> {
    match literal_in(of) {
        Some(Written::Int(n)) => Some(n),
        _ => None,
    }
}

/// Whether a list takes a factor of what is computed over to the number, as
/// `==` does: `d * 49 in (1)`.
pub open spec fn factor_taken_over(q: Asked, side: Expr, value: Expr) -> bool {
    !(step_of(q, side, double_typed(q, value), whole_in(value)) is Stays)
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
    if kind is Unknown {
        of matches Written::Real(bits, _) && (bits == 0x8000_0000_0000_0000u64 || scaled(
            bits,
        ) as int % two_to(1074) as int != 0)
    } else {
        (of is Int || of is Real) && !same_number(itself(rounded_to(kind, of)), itself(of))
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
    &&& !planned_null(other)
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
    &&& how is In && !(bare(q, of).says is Field)
    &&& is_ored(whole) && one_value(values)
    &&& exists|i: int|
        0 <= i < values.len() && another_in_a_list(q, unplussed(of), #[trigger] values[i])
}

// Lists.
/// The operator as the query writes it, for a box. A box is asked without `not`,
/// and its answer turned.
pub open spec fn text_of_how(how: How) -> Text {
    match how {
        How::In => "in"@,
        How::InFold => "in~"@,
        How::Is => ":"@,
        How::Like => "like"@,
        How::LikeFold => "like~"@,
        How::Regex => "regex"@,
        How::RegexFold => "regex~"@,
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

/// Whether a value of a list is `null`: the word, or an optional field.
/// Elasticsearch refuses a list with a field that an index has, so `?name` there
/// is one that none has: `not 5 in (?gone)` finds nothing, as `not 5 in (null)`
/// does, and `1 in (?gone, 1)` every event.
pub open spec fn listed_null(x: Expr) -> bool {
    x.says is Null || x.says matches Says::Field { optional: true, .. }
}

/// Whether all values are "literals of the kind the operator takes": `in` takes
/// any, the others texts. `null` is a box of its own.
pub open spec fn takes(how: How, values: Seq<Expr>) -> bool {
    forall|i: int|
        0 <= i < values.len() ==> (literal_in(#[trigger] values[i]) matches Some(w) && (how is In
            || w is Text || w is Null)) || listed_null(values[i])
}

/// Whether there is a `null` among the values.
pub open spec fn lists_null(values: Seq<Expr>) -> bool {
    exists|i: int| 0 <= i < values.len() && listed_null(#[trigger] values[i])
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
    match how {
        How::In | How::InFold => false,
        How::Is | How::LikeFold => all(|p: Text| all_stars(p)),
        How::Like => all(|p: Text| all_stars(p) || exact(p)),
        // The expressions of a list are one expression.
        How::Regex => every_expression(patterns_in(among)) || among.len() == 1 && (
        among[0] matches Written::Text(p) && one_text_in(p) is Some),
        How::RegexFold => every_expression(patterns_in(among)),
    }
}

// Rounding in a list: "one beside what a script computes is not [rounded], but
// in a list: there it is rounded to a `float` or a whole number where the
// computed value is one".
/// The whole number nearest to a double, halves up, as Java rounds.
pub open spec fn half_up(bits: u64) -> int {
    down(2 * scaled(bits) + two_to(1074), 2 * two_to(1074) as int)
}

/// A literal of a list, as it is compared with what a script computes of a kind.
/// One past every whole number of 64 bits stays what it is.
pub open spec fn rounded_to(kind: Kind, w: Written) -> Written {
    match kind {
        Kind::Whole => match w {
            Written::Real(bits, _) if fits(half_up(bits)) => Written::Int(half_up(bits)),
            _ => w,
        },
        Kind::Float => as_float(w),
        Kind::Double => as_double_of(w),
        Kind::Unknown => w,
    }
}

/// The same of each.
pub open spec fn all_rounded(q: Asked, of: Expr, among: Seq<Written>) -> Seq<Written> {
    among.map_values(|w: Written| rounded_to(number_kind(q, of), w))
}

/// A list asked of a field: "a literal beside such a field is rounded". No field
/// holds a minus zero, so the one in a list finds nothing.
pub open spec fn finds_in_field(q: Asked, how: How, field: Expr, among: Seq<Written>) -> bool {
    match field.says {
        Says::Field { name, .. } => {
            let v = value_of(q, name@);
            let kind = field_kind(q, name@, type_in(q, field));
            // Only `in` reads a literal as the field's type: the others take texts.
            let own = if how is In {
                among.map_values(|w: Written| indexed_as(kind, w))
            } else {
                among
            };
            index_finds(q, how, v, own.filter(|w: Written| !written_minus(w)))
        },
        _ => false,
    }
}

/// Whether a literal is minus zero.
pub open spec fn written_minus(of: Written) -> bool {
    of matches Written::Real(bits, _) && bits == 0x8000_0000_0000_0000u64
}

/// Whether what is looked for, which reads a mapped field, is among the
/// literals. A field is asked of the index, also as `+f` and as `string(f)` of
/// text. With a `-` before it a script computes it, for a list takes no sign
/// over to its literals as `==` does: of `d` = 0.0 and -2.0, `(-d) == 0` finds
/// the first, and `(-d) in (0)` and `(-d) in (0, 2)` do not.
pub open spec fn finds(q: Asked, how: How, of: Expr, among: Seq<Written>) -> bool {
    if bare(q, of).says is Field {
        finds_in_field(q, how, bare(q, of), among)
    } else {
        script_lists(q, how, of, among, false)
    }
}

/// What a script computes for a list to be asked of. Only `in` asks for the sign of a zero, as
/// `==` does: the other operators ask for texts.
pub open spec fn listed_value(q: Asked, how: How, of: Expr, picks: Seq<Value>) -> Value {
    if how is In {
        computed(q, of, picks)
    } else {
        worked(q, of, picks)
    }
}

/// Whether for some picks of its fields what a script computes is among the literals. Where no
/// index has a field of it there is one pick, that each has no value. `constant`: it reads none,
/// or none that an index has.
pub open spec fn script_lists(
    q: Asked,
    how: How,
    of: Expr,
    among: Seq<Written>,
    constant: bool,
) -> bool {
    exists|picks: Seq<Value>| #[trigger]
        are_picks(q, reads(of), picks) && !stops(q, of, picks, false) && script_finds(
            q,
            how,
            listed_value(q, how, of, picks),
            all_rounded(q, of, among),
            constant,
        )
}

/// What stands on the left of a list and is a box, as beside `==` ([`computed_beside`]): what
/// reads fields only as places ([`only_places`]), which Elasticsearch computes when it plans the
/// query and compares as a constant then (`substring("abc", ?gone) : "ABC"` finds every event
/// and `substring("abc", ?gone) : "AB*"` none, measured); and a long run without a field, which a
/// script stops at where it comes to `null` on the way.
pub open spec fn unfollowed(of: Expr) -> bool {
    ||| only_places(of)
    ||| literal_in(of) is None && !names_a_field(of) && names_on_the_way(of)
}

/// Whether a list is a box: what only Elasticsearch says of `null` in a list, and of
/// values that are not of the operator's kind. A condition in a list is computed as
/// a value, which is not read.
pub open spec fn boxed_list(q: Asked, whole: Expr, how: How, of: Expr, values: Seq<Expr>) -> bool
    decreases of, 1nat,
{
    ||| !takes(how, values)
    ||| lists_null(values) && !(how is In) && !((how is Is || how is InFold) && !(bare(
        q,
        of,
    ).says is Field) && !is_field(of) && !is_condition(of))
}

/// What a list asks about: the field it is, or what a script computes.
pub open spec fn listed_side(q: Asked, of: Expr) -> Expr {
    if bare(q, of).says is Field {
        bare(q, of)
    } else {
        of
    }
}

/// Whether a number is further than 2^24 from 0, where a `float` does not hold every
/// whole number.
pub open spec fn past_floats(v: Value) -> bool {
    is_numeric(v) && bits_of(v) % 0x8000_0000_0000_0000u64 > 0x4170_0000_0000_0000u64
}

/// Whether what a script computes is an `integer`: Elasticsearch reads the numbers of a list
/// as one then.
pub open spec fn int_typed(q: Asked, of: Expr) -> bool
    decreases of,
    via int_typed_ends
{
    match of.says {
        Says::Number(text) => number_written(text@) matches Some(Written::Int(n)) && !past_int(
            Written::Int(n),
        ),
        Says::Field { .. } => type_in(q, of) is Int,
        Says::Signed { of: a, .. } => int_typed(q, *a),
        Says::Math(..) => forall|i: int|
            0 <= i < parts_of(of).len() ==> int_typed(q, #[trigger] parts_of(of)[i]),
        Says::Call { name, .. } => name@ == "length"@ || name@ == "indexOf"@ || calc_of(
            name@,
        ) is Some && forall|i: int|
            0 <= i < parts_of(of).len() ==> int_typed(q, #[trigger] parts_of(of)[i]),
        _ => false,
    }
}

#[via_fn]
proof fn int_typed_ends(q: Asked, of: Expr) {
    lemma_parts_smaller(of);
}

/// Whether a whole number is none of 32 bits.
pub open spec fn past_int(of: Written) -> bool {
    of matches Written::Int(n) && !(-0x8000_0000 <= n < 0x8000_0000)
}

/// Whether Elasticsearch refuses a number in a list, as it reads each as the `integer` that a
/// script computes: `length(s) in (2147483648, 2)` fails with "out of [integer] range"
/// (measured), also of 2147483647.5, which it rounds first.
pub open spec fn refused_int(q: Asked, side: Expr, among: Seq<Written>) -> bool {
    int_typed(q, side) && exists|i: int|
        0 <= i < among.len() && past_int(rounded_to(number_kind(q, side), #[trigger] among[i]))
}

/// Whether no node says `in` of a number: of a kind nobody gave, a field's mapping
/// says which number minus zero is, and a script may round a fraction. What a script computes
/// of such a kind may also be a whole number, for which -0.0 is 0 (`(n + 1) in (-0.0)` finds
/// -1), or a `float`, for which 16777217 is 16777216 (both measured), or an `integer`. And beside what a script
/// computes no node says a number of 2^53 or more, as beside `==` ([`unsaid`]): Elasticsearch
/// compares it as a double where one of the two is one, and the module exactly.
pub open spec fn unsaid_number(kind: Kind, field: bool, of: Written) -> bool {
    if field {
        kind is Unknown && written_minus(of)
    } else {
        kind is Unknown && ((of matches Written::Real(bits, _) && scaled(bits) % (two_to(
            1074,
        ) as int) != 0) || written_minus(of) || past_floats(itself(of))) || past_doubles(
            itself(rounded_to(kind, of)),
        )
    }
}

/// Whether a list that a page gives an answer to is a box, but for one in an `or`
/// ([`ored_box`]).
pub open spec fn listed_box(q: Asked, how: How, of: Expr, values: Seq<Expr>) -> bool {
    let side = listed_side(q, of);
    let field = side.says is Field;
    let among = listed_literals(values);
    ||| how is In && exists|i: int|
        0 <= i < among.len() && unsaid_number(number_kind(q, side), field, #[trigger] among[i])
    ||| (how is Regex || how is RegexFold) && !every_expression(patterns_in(among)) && unsaid_regex(
        how is RegexFold,
        field,
        patterns_in(among),
    )
    ||| how is In && anywhere(of, scaled_field(q))
    ||| how is In && !field && refused_int(q, side, among)
}

/// A list beside what is known when the query is planned.
pub open spec fn listed_constant(
    q: Asked,
    how: How,
    negated: bool,
    of: Expr,
    values: Seq<Expr>,
) -> Option<bool> {
    let among = listed_literals(values);
    if constant(q, of) is Missing {
        if false_of_null(how, among) {
            Some(negated)
        } else {
            None
        }
    } else if script_lists(q, how, of, among, true) {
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
            if boxed_list(q, whole, how, *of, values@) || how is In && anywhere(
                *of,
                scaled_field(q),
            ) || !is_condition(*of) && listed_box(q, how, *of, values@) && !ored_box(
                q,
                whole,
                how,
                *of,
                values@,
            ) {
                Some(asked(q, text_of_how(how), c.at) != negated)
            } else if how is In && lists_null(values@) && forall|i: int|
                0 <= i < values@.len() ==> listed_null(#[trigger] values@[i]) {
                // "With nothing else in it `not in` does not either."
                None
            } else if is_condition(*of) {
                // A box says whether the truth value is in the list. Without an answer the list
                // has none (`not ((?gone > 1) in (true))` finds nothing), and beside a `null`
                // neither has one that is not found when the query is planned (`not ((1 > 2) in
                // (true, null))` finds nothing, measured).
                let says = asked(q, text_of_how(how), c.at);
                if answer(q, whole, *of) is None || lists_null(values@) && !mapped_in(q, *of)
                    && !says {
                    None
                } else {
                    Some(says != negated)
                }
            } else if unfollowed(*of) && !(bare(q, *of).says is Field) && !(lists_null(values@)
                && forall|i: int| 0 <= i < values@.len() ==> listed_null(#[trigger] values@[i])) {
                Some(asked(q, text_of_how(how), c.at) != negated)
            } else if !mapped_in(q, *of) {
                if ored_box(q, whole, how, *of, values@) && !(constant(q, *of) is Missing) {
                    Some(asked(q, text_of_how(how), c.at) != negated)
                } else {
                    listed_constant(q, how, negated, *of, values@)
                }
            } else if ored_box(q, whole, how, *of, values@) {
                Some(asked(q, text_of_how(how), c.at) != negated)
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

/// What a script asks of the values it computed for a call written at `at`.
/// Networks that are not written as texts are left to Elasticsearch.
pub open spec fn script_says(
    q: Asked,
    at: ByteSpan,
    name: Text,
    folded: bool,
    args: Seq<Expr>,
    given: Seq<Value>,
) -> bool {
    if name == "cidrMatch"@ && !texts_follow(args) {
        asked(q, text_of_call(name, folded), at)
    } else {
        script_holds(q, name, folded, given)
    }
}

/// Whether a script runs for these picks of the fields its arguments read.
pub open spec fn script_runs(q: Asked, args: Seq<Expr>, picks: Seq<Value>) -> bool {
    &&& are_picks(q, all_reads(args), picks)
    &&& !some_argument_stops(q, args, picks, false, args.len())
}

/// Whether a script runs for these picks and holds.
pub open spec fn runs_and_holds(
    q: Asked,
    at: ByteSpan,
    name: Text,
    folded: bool,
    args: Seq<Expr>,
    picks: Seq<Value>,
) -> bool {
    script_runs(q, args, picks) && script_says(
        q,
        at,
        name,
        folded,
        args,
        all_worked(q, args, picks),
    )
}

/// Whether a script runs for these picks and computes a value of each argument.
pub open spec fn runs_with_values(q: Asked, args: Seq<Expr>, picks: Seq<Value>) -> bool {
    &&& script_runs(q, args, picks)
    &&& forall|i: int| 0 <= i < args.len() ==> there(#[trigger] all_worked(q, args, picks)[i])
}

/// Whether every field read is optional and no index has it.
pub open spec fn none_mapped(q: Asked, read: Seq<(Text, bool)>) -> bool {
    &&& read.len() > 0
    &&& forall|i: int| 0 <= i < read.len() ==> (#[trigger] read[i]).1 && !is_mapped(q, read[i].0)
}

/// A predicate that a script computes. Of values known when the query is planned,
/// null gives no answer. Else it is computed of what each event has, and where no
/// index has a field it reads there is an answer only if every argument has a
/// value nonetheless: over `{s:"a"}`, Elasticsearch 9.5.6 finds it with
/// `startsWith(substring("abc", ?gone), "a")` and `not startsWith(substring("abc",
/// ?gone), "b")`, and not with `startsWith(?gone, "a")`.
pub open spec fn script_call(q: Asked, c: Expr) -> Option<bool> {
    match c.says {
        Says::Call { name, folded, args } => {
            let holds = exists|picks: Seq<Value>| #[trigger]
                runs_and_holds(q, c.at, name@, folded, args@, picks);
            let unanswered = if !some_names(args@) {
                exists|i: int| 0 <= i < args@.len() && !there(#[trigger] constant(q, args@[i]))
            } else {
                none_mapped(q, all_reads(args@)) && !exists|picks: Seq<Value>| #[trigger]
                    runs_with_values(q, args@, picks)
            };
            if unanswered {
                None
            } else {
                Some(holds)
            }
        },
        _ => None,
    }
}

/// Whether an argument after the first names a field.
pub open spec fn later_named(args: Seq<Expr>) -> bool {
    exists|i: int| 1 <= i < args.len() && names_a_field(#[trigger] args[i])
}

/// A call as a condition: `startsWith`, `endsWith`, `stringContains` or
/// `cidrMatch`; any other name, and another count of arguments, are refused and
/// a box. A field beside texts is asked of the index.
///
/// An optional first argument that no index has gives no answer only where no
/// other argument reads a mapped field. Elasticsearch 9.5.6, over `{s:"a"}` and
/// `{}`: `not startsWith(?gone, s)` finds both, `not startsWith(?gone, "a")`
/// finds nothing.
pub open spec fn call(q: Asked, c: Expr) -> Option<bool> {
    match c.says {
        Says::Call { name, folded, args } => {
            let boxed = Some(asked(q, text_of_call(name@, folded), c.at));
            let odd = name@ == "cidrMatch"@ && odd_network(args@);
            if !is_predicate(name@) || !allowed(q, name@, args@) {
                boxed
            } else {
                match bare(q, args@[0]).says {
                    Says::Field { name: field, optional } => if optional && !is_mapped(q, field@)
                        && !mapped_in(q, c) {
                        None
                    } else if odd || !texts_follow(args@) && !later_named(args@) {
                        boxed
                    } else if texts_follow(args@) {
                        Some(index_holds(q, name@, folded, value_of(q, field@), texts_after(args@)))
                    } else {
                        script_call(q, c)
                    },
                    Says::Unnamed(_) => boxed,
                    _ => if odd {
                        boxed
                    } else {
                        script_call(q, c)
                    },
                }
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
            ||| how is In && !is_condition(*of) && lists_null(values@) && forall|i: int|
                0 <= i < values@.len() ==> listed_null(#[trigger] values@[i]) && !anywhere(
                    *of,
                    scaled_field(q),
                )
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
