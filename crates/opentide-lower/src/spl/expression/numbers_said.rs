//! What a call of a function of numbers gives when its arguments are what the meaning says.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::called_said::{calls_it, lemma_argument_taken, lemma_call_is, lemma_held_settled};
#[cfg(verus_keep_ghost)]
use super::doubles::{SIGN, lemma_same_double};
#[cfg(verus_keep_ghost)]
use super::extremes_said::{are_held, is_held};
#[cfg(verus_keep_ghost)]
use super::number_calls::How;
#[cfg(verus_keep_ghost)]
use super::numbered::{Of, angle_of, is_counted, log_to, rounded_value};
#[cfg(verus_keep_ghost)]
use super::reach::{in_64, lemma_reach_numbers, lemma_reach_part, told_reach};
#[cfg(verus_keep_ghost)]
use super::sides::{lemma_no_list, lemma_side, may_be_number, may_be_text, side};
#[cfg(verus_keep_ghost)]
use super::texts_said::place_written;
#[cfg(verus_keep_ghost)]
use super::{
    Made, Meant, Val, asked, made_said, told_condition, told_covered, told_known, told_made,
    told_type, told_val, types_of,
};
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
#[cfg(verus_keep_ghost)]
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::conditions::is_whole;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::made_number;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::numbers::{
    ceiling_of, floor_of, given, is_one, kept, of_doubles, real_named, rounded_count, rounded_to,
    to_number,
};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::typing::{Checked, call_type, column, function_column, known};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::{Ty, as_number, call_made, chosen, written_whole};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::{Layout, On, plain};
#[cfg(verus_keep_ghost)]
use crate::spl::plain::{Expr, Says};
#[cfg(verus_keep_ghost)]
use crate::spl::table::{Column, Kind, Table};
#[cfg(verus_keep_ghost)]
use crate::told::worth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::exact::real_function;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{
    Operation, RealFunction, absolute, arithmetic, clocked, fraction, is_finite, number, real_call,
    real_value,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{fits, read_number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
use vstd::prelude::*;

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- What is written
/// The functions of one number.
pub(in crate::spl) open spec fn of_one_number(name: Text) -> bool {
    ||| name == "tonumber"@
    ||| name == "round"@
    ||| name == "abs"@
    ||| name == "floor"@
    ||| name == "ceil"@
    ||| name == "ceiling"@
    ||| name == "ln"@
    ||| name == "log"@
    ||| name == "sqrt"@
    ||| name == "sin"@
    ||| name == "cos"@
    ||| name == "tan"@
    ||| name == "asin"@
    ||| name == "acos"@
    ||| name == "atan"@
}

/// The functions of numbers that are proved, by their name.
pub(in crate::spl) open spec fn is_computed(name: Text) -> bool {
    ||| of_one_number(name)
    ||| name == "atan2"@
    ||| name == "pi"@
    ||| name == "min"@
    ||| name == "max"@
    ||| of_bits(name)
}

/// The functions of the bits of two numbers.
pub(in crate::spl) open spec fn of_bits(name: Text) -> bool {
    name == "bit_and"@ || name == "bit_or"@ || name == "bit_xor"@
}

/// Whether a number that a bit function reads is held, and no address, which no field of
/// Splunk is.
pub(in crate::spl) open spec fn bit_held(a: Meant) -> bool {
    is_held(a.v) && !(plain(a.v) is Ip)
}

/// The digits of `round` that are proved: 10 to the power of more is no whole number of a
/// module.
pub(in crate::spl) open spec fn digits_held(of: Expr) -> bool {
    place_written(of) matches Some(n) && 0 <= n <= 18
}

/// The base of `log` that is written.
pub(in crate::spl) open spec fn base_held(of: Expr) -> bool {
    place_written(of) matches Some(n) && n > 1
}

/// The functions that compute a number and are proved.
pub(in crate::spl) open spec fn is_number_call(name: Text, args: Seq<Expr>) -> bool {
    ||| of_one_number(name) && args.len() == 1
    ||| name == "round"@ && args.len() == 2 && digits_held(args[1])
    ||| name == "log"@ && args.len() == 2 && base_held(args[1])
    ||| name == "atan2"@ && args.len() == 2
    ||| name == "pi"@ && args.len() == 0
    ||| of_bits(name) && args.len() == 2
}

/// The functions of numbers that are found by their names alone: `atan2`, `pi` and the bits.
pub(in crate::spl) open spec fn found_apart(name: Text, args: Seq<Expr>) -> bool {
    ||| name == "atan2"@ && args.len() == 2
    ||| name == "pi"@ && args.len() == 0
    ||| of_bits(name) && args.len() == 2
}

/// The digits that `round` is asked for.
pub(in crate::spl) open spec fn digits_of(written: Seq<Expr>) -> nat {
    if written.len() == 2 {
        match written_whole(written[1]) {
            Some(n) if n >= 0 => n as nat,
            _ => 0,
        }
    } else {
        0
    }
}

/// Whether what a function of numbers computes is one that the module holds: the meaning has
/// a number where Splunk's is within 64 bits; `round` counts within them too; and no text is
/// a zero with a sign, which the module's arithmetic has without it. And whether the meaning
/// says of a number that it is whole.
pub(in crate::spl) open spec fn numbers_reached(
    name: Text,
    args: Seq<Meant>,
    written: Seq<Expr>,
) -> bool {
    &&& name == "isint"@ && args.len() == 1 ==> is_whole(args[0]) is Some
    &&& is_one(name) && args.len() > 0 ==> {
        &&& given(name, args, written) is Some
        &&& name == "round"@ ==> (as_number(args[0]) matches Some(x) ==> (rounded_count(
            x,
            digits_of(written),
        ) matches Some(k) && fits(k)))
        &&& name == "tonumber"@ ==> (to_number(args[0]).v matches Value::Real(bits) ==> is_finite(
            bits,
        ) && bits != SIGN) && (args[0].ty is Str ==> reads_as_it_is(args[0].v))
        &&& name == "min"@ || name == "max"@ ==> are_held(args)
        &&& of_bits(name) && args.len() == 2 ==> bit_held(args[0]) && bit_held(args[1])
    }
}

impl How {
    /// Whether a call is one of it.
    pub(super) open spec fn names(self, name: Text, args: Seq<Expr>) -> bool {
        match self {
            How::Number => name == "tonumber"@ && args.len() == 1,
            How::Round(digits) => name == "round"@ && ((args.len() == 1 && digits == 0) || (
            args.len() == 2 && place_written(args[1]) == Some(digits as int) && digits <= 18)),
            How::One(of) => args.len() == 1 && match of {
                Of::Size => name == "abs"@,
                Of::Down => name == "floor"@,
                Of::Up => name == "ceil"@ || name == "ceiling"@,
                Of::Root => name == "sqrt"@,
                Of::Natural => name == "ln"@,
                Of::Sin => name == "sin"@,
                Of::Cos => name == "cos"@,
                Of::Tan => name == "tan"@,
                Of::Asin => name == "asin"@,
                Of::Acos => name == "acos"@,
                Of::Atan => name == "atan"@,
            },
            How::Log(base) => name == "log"@ && ((args.len() == 1 && base == 10) || (args.len() == 2
                && place_written(args[1]) == Some(base as int) && base > 1)),
        }
    }

    /// What the meaning says that it gives; none where that is a box.
    #[verifier::opaque]
    pub(super) open spec fn gives(self, a: Meant) -> Option<Meant> {
        match self {
            How::Number => Some(to_number(a)),
            How::Round(digits) => rounded_to(a, digits as int),
            How::One(Of::Size) => kept(a, |x: Value| absolute(x)),
            How::One(Of::Down) => kept(a, |x: Value| floor_of(x)),
            How::One(Of::Up) => kept(a, |x: Value| ceiling_of(x)),
            How::One(of) => Some(of_doubles(of.real(), a, made_number(Value::Int(0)))),
            How::Log(base) => Some(
                of_doubles(RealFunction::Log, a, made_number(Value::Int(base as int))),
            ),
        }
    }

    /// Whether what it computes of a value is held.
    pub(super) open spec fn reached(self, a: Meant) -> bool {
        &&& self.gives(a) is Some
        &&& self matches How::Round(digits) ==> (as_number(a) matches Some(x) ==> (rounded_count(
            x,
            digits as nat,
        ) matches Some(k) && fits(k)))
        &&& self is Number ==> (to_number(a).v matches Value::Real(bits) ==> is_finite(bits) && bits
            != SIGN)
        &&& self is Number && a.ty is Str ==> reads_as_it_is(a.v)
    }
}

// ---- What the meaning calls
/// The name is none of the functions that the meaning tells by themselves, nor one of those
/// before the numbers.
#[verifier::spinoff_prover]
proof fn lemma_no_other(name: Text)
    requires
        is_computed(name),
    ensures
        name != "mvfilter"@,
        name != "mvmap"@,
        name != "split"@,
        name != "if"@,
        name != "case"@,
        name != "validate"@,
        name != "coalesce"@,
        name != "ifnull"@,
        name != "nullif"@,
        !calls::texts::is_one(name),
        !calls::lists::is_one(name),
        !calls::conditions::is_one(name),
        is_one(name),
{
    letters!["tonumber" "round" "abs" "floor" "ceil" "ceiling" "ln" "log" "sqrt" "sin" "cos" "tan"
        "asin" "acos" "atan" "atan2" "pi" "min" "max" "bit_and" "bit_or" "bit_xor" "mvfilter" "mvmap" "split" "if" "case" "validate"
        "coalesce" "ifnull" "nullif" "len" "length" "lower" "ltrim" "md5" "replace" "rtrim" "sha1"
        "sha256" "sha512" "substr" "tostring" "trim" "upper" "urldecode" "mvappend" "mvcount"
        "mvdedup" "mvfind" "mvindex" "mvjoin" "mvsort" "mvzip" "isint" "isnum" "isstr" "like"
        "match" "cidrmatch" "in"];
}

/// It chooses nothing.
#[verifier::spinoff_prover]
proof fn lemma_chooses_none(name: Text, args: Seq<Meant>)
    requires
        is_computed(name),
    ensures
        chosen(name, args) is None,
{
    letters!["tonumber" "round" "abs" "floor" "ceil" "ceiling" "ln" "log" "sqrt" "sin" "cos" "tan"
        "asin" "acos" "atan" "atan2" "pi" "min" "max" "bit_and" "bit_or" "bit_xor" "isnull" "isnotnull" "if" "case" "validate" "coalesce"
        "ifnull" "nullif" "null" "true" "false"];
}

/// What the meaning gives of a call.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_given(on: On, name: Text, args: Seq<Meant>, written: Seq<Expr>)
    requires
        is_computed(name),
        args.len() == written.len(),
        given(name, args, written) is Some,
    ensures
        call_made(on, name, args, written) == given(name, args, written)->0,
        name != "mvfilter"@,
        name != "mvmap"@,
{
    hide(given);
    hide(chosen);
    hide(calls::texts::is_one);
    hide(calls::lists::is_one);
    hide(calls::conditions::is_one);
    hide(is_one);
    lemma_no_other(name);
    lemma_chooses_none(name, args);
    reveal(calls::given);
}

/// What the numbers say of it.
#[verifier::spinoff_prover]
proof fn lemma_how_gives(how: How, name: Text, args: Seq<Meant>, written: Seq<Expr>)
    requires
        how.names(name, written),
        args.len() == written.len(),
    ensures
        given(name, args, written) == how.gives(args[0]),
        is_number_call(name, written),
        how matches How::Round(digits) ==> digits_of(written) == digits,
        (how is Round) == (name == "round"@),
        (how is Number) == (name == "tonumber"@),
        is_one(name),
{
    hide(kept);
    hide(rounded_to);
    hide(to_number);
    hide(of_doubles);
    hide(rounded_count);
    reveal(How::gives);
    letters!["tonumber" "round" "abs" "floor" "ceil" "ceiling" "ln" "log" "sqrt" "sin" "cos" "tan"
        "asin" "acos" "atan" "atan2" "pi" "min" "max" "bit_and" "bit_or" "bit_xor"];
}

/// What is known of it before there is a row.
#[verifier::spinoff_prover]
proof fn lemma_column(name: Text, args: Seq<Expr>)
    requires
        is_number_call(name, args),
    ensures
        forall|columns: Seq<Column>, types: Seq<Checked>|
            columns.len() == args.len() ==> #[trigger] function_column(name, columns, types, args)
                == column(Kind::Num, false),
{
    hide(crate::spl::meaning::values::typing::picked);
    letters!["isnull" "isnotnull" "isnum" "isint" "isstr" "isbool" "isarray" "isdouble" "isjson"
        "ismv" "isobject" "json_has_key_exact" "like" "match" "cidrmatch" "searchmatch" "true"
        "false" "in" "abs" "ceil" "ceiling" "floor" "ln" "sqrt" "sin" "cos" "tan" "asin" "acos"
        "atan" "tonumber" "atan2" "pi" "round" "log" "bit_and" "bit_or" "bit_xor"];
}

/// The type that Splunk's check finds of it.
#[verifier::spinoff_prover]
proof fn lemma_type(name: Text, args: Seq<Expr>)
    requires
        is_number_call(name, args),
    ensures
        forall|types: Seq<Checked>| #[trigger] call_type(name, types) == Checked::Num,
{
    letters!["isnull" "isnotnull" "isnum" "isint" "isstr" "isbool" "isarray" "isdouble" "isjson"
        "ismv" "isobject" "json_has_key_exact" "like" "match" "cidrmatch" "searchmatch" "true"
        "false" "in" "if" "case" "coalesce" "ifnull" "min" "max" "nullif" "split" "mvzip" "null"
        "lower" "upper" "trim" "ltrim" "rtrim" "substr" "replace" "urldecode" "mvjoin" "mvindex"
        "mvdedup" "mvsort" "mvappend" "mvmap" "mvfilter" "tostring" "printf" "md5" "sha1" "sha256"
        "sha512" "strftime" "validate" "abs" "ceil" "ceiling" "floor" "ln" "log" "sqrt" "sin" "cos"
        "tan" "asin" "acos" "atan" "tonumber" "atan2" "pi" "round" "bit_and" "bit_or" "bit_xor"];
}

/// What is known of such a call.
#[verifier::spinoff_prover]
proof fn lemma_call_known(cols: Layout, of: Expr, name: Text, args: Seq<Expr>)
    requires
        calls_it(of, name, args),
        is_number_call(name, args),
    ensures
        told_known(cols, of) == column(Kind::Num, false),
{
    hide(function_column);
    hide(calls::texts::is_one);
    hide(calls::lists::is_one);
    hide(calls::conditions::is_one);
    hide(is_one);
    hide(crate::spl::meaning::values::typing::picked);
    hide(crate::spl::meaning::values::typing::either_column);
    lemma_no_other(name);
    lemma_column(name, args);
    reveal(told_known);
}

/// And its type.
#[verifier::spinoff_prover]
proof fn lemma_call_checked(of: Expr, name: Text, args: Seq<Expr>)
    requires
        calls_it(of, name, args),
        is_number_call(name, args),
    ensures
        told_type(of) == Checked::Num,
        !told_condition(of),
{
    hide(calls::texts::is_one);
    hide(calls::lists::is_one);
    hide(calls::conditions::is_one);
    hide(is_one);
    hide(crate::spl::meaning::values::typing::argument_refused);
    hide(crate::spl::meaning::values::typing::written_refused);
    hide(crate::spl::meaning::values::typing::takes);
    hide(call_type);
    lemma_no_other(name);
    lemma_type(name, args);
    reveal(told_type);
    reveal(told_condition);
}

// ---- What the terms are worth
/// The number that the meaning reads is that of the side.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_read(of: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(of, w, at, a),
        !may_be_text(of),
    ensures
        as_number(a) == number(side(a)),
        !clocked(one(side(a))) && !(one(side(a)) is Bool),
        as_number(a) matches Some(x) ==> (x is Int || x is Real) && number(x) == Some(x),
{
    lemma_side(of, w, at, a);
    lemma_no_list(of, w, at, a);
    if !(a.v is Missing) && !(a.v is List) {
        assert(listed(a.v)[0] == a.v);
        assert(crate::spl::meaning::is_of(of.kind, listed(a.v)[0]));
    }
}

/// A function of doubles of one number goes by that one alone.
#[verifier::spinoff_prover]
proof fn lemma_one_double(f: RealFunction, x: Value, y: Value, z: Value)
    requires
        !(f is Log || f is Pow || f is Atan2),
        number(y) is Some,
        number(z) is Some,
    ensures
        real_call(f, x, y) == real_call(f, x, z),
{
    reveal(real_function);
}

/// The functions of one number, by what the module's give.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_one_given(of: Of, x: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
        !may_be_text(x),
        How::One(of).gives(a) is Some,
    ensures
        How::One(of).gives(a) == Some(made_number(of.gives(side(a)))),
        !clocked(one(side(a))),
{
    hide(floor_of);
    hide(ceiling_of);
    hide(absolute);
    hide(real_call);
    reveal(How::gives);
    lemma_read(x, w, at, a);
    if let Some(n) = as_number(a) {
        if !(of is Size || of is Down || of is Up) {
            lemma_one_double(of.real(), n, Value::Int(0), n);
        }
    }
}

/// A logarithm to a base.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_log_given(base: i64, x: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
        !may_be_text(x),
    ensures
        How::Log(base).gives(a) == Some(made_number(log_to(side(a), base as int))),
{
    hide(real_call);
    reveal(How::gives);
    lemma_read(x, w, at, a);
}

/// The angle of a point.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_angle_given(y: Val, x: Val, w: World, at: Scope, a: Meant, b: Meant)
    requires
        told_val(y, w, at, a),
        told_val(x, w, at, b),
        !may_be_text(y),
        !may_be_text(x),
    ensures
        of_doubles(RealFunction::Atan2, a, b) == made_number(angle_of(side(a), side(b))),
{
    lemma_read(y, w, at, a);
    lemma_read(x, w, at, b);
}

/// `round`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_round_given(digits: u32, x: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
        !may_be_text(x),
        How::Round(digits).reached(a),
    ensures
        How::Round(digits).gives(a) == Some(made_number(rounded_value(side(a), digits as nat))),
        is_counted(side(a), digits as nat),
        !clocked(one(side(a))) && !(one(side(a)) is Bool),
{
    hide(rounded_count);
    reveal(How::gives);
    lemma_read(x, w, at, a);
}

/// Whether the text of a value reads as the number that the value is. One of a list of numbers
/// is a text to Splunk, and a number in a module.
pub(in crate::spl) open spec fn reads_as_it_is(v: Value) -> bool {
    !(v is Missing) ==> (as_text(plain(v)) matches Some(s) ==> number(plain(v)) == read_number(s))
}

/// What `tonumber` reads: a number as it is, and all else as its text.
pub(super) open spec fn read_as(x: Val, v: Value) -> Value {
    if x.types.field {
        as_kind(v, crate::words::Kind::Str, None)
    } else {
        v
    }
}

/// A number times 1 is itself.
#[verifier::spinoff_prover]
proof fn lemma_once(x: Value, v: Value)
    requires
        number(v) == Some(x),
        !clocked(one(v)),
        x matches Value::Int(n) ==> fits(n),
        x matches Value::Real(bits) ==> is_finite(bits) && bits != SIGN,
        x is Int || x is Real,
    ensures
        arithmetic(Operation::Multiply, v, Value::Int(1)) == x,
{
    reveal_with_fuel(one, 2);
    if let Value::Real(bits) = x {
        lemma_same_double(bits);
        assert(fraction(x).0 * 1 == fraction(x).0);
        assert(fraction(x).1 * 1 == fraction(x).1);
    }
}

/// `tonumber` by that text or number times 1.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_number_given(x: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
        in_64(a),
        How::Number.reached(a),
        !(x.types.field && may_be_number(x)),
    ensures
        How::Number.gives(a) == Some(
            made_number(arithmetic(Operation::Multiply, read_as(x, side(a)), Value::Int(1))),
        ),
{
    reveal(How::gives);
    lemma_side(x, w, at, a);
    lemma_no_list(x, w, at, a);
    let v = side(a);
    if a.v is Missing || a.v is List {
        assert(as_text(v) is None) by {
            if a.v is List {
                assert(one(v) == v);
            }
        }
        if let Value::List(items) = a.v {
            assert(items.len() > 0);
        }
    } else {
        super::sides::lemma_types(x, w, at, a);
        crate::called::lemma_has_text(v);
        let made = to_number(a).v;
        let read = read_as(x, v);
        if a.ty is Num {
            assert(listed(a.v)[0] == a.v);
            assert(crate::spl::meaning::is_of(x.kind, listed(a.v)[0]));
            lemma_once(made, read);
        } else {
            let s = as_text(v)->0;
            assert(number(read) == read_number(s));
            if let Some(n) = read_number(s) {
                lemma_once(n, read);
            }
        }
    }
}

/// `tonumber` of a number is that number.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_number_itself(x: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
        may_be_number(x) && !may_be_text(x) && !x.types.field,
        !x.list,
    ensures
        How::Number.gives(a) == Some(made_number(side(a))),
{
    reveal(How::gives);
    lemma_side(x, w, at, a);
    lemma_no_list(x, w, at, a);
    if !(a.v is Missing) {
        super::sides::lemma_types(x, w, at, a);
        crate::called::lemma_has_text(side(a));
    }
}

/// What such a function gives is a number or nothing.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_gives_number(how: How, x: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
        how.gives(a) is Some,
    ensures
        is_numeric(how.gives(a)->0),
{
    reveal(How::gives);
    lemma_side(x, w, at, a);
    lemma_no_list(x, w, at, a);
    if how is Number && !(a.v is Missing) && !(a.v is List) {
        assert(listed(a.v)[0] == a.v);
        assert(crate::spl::meaning::is_of(x.kind, listed(a.v)[0]));
    }
}

/// Whether this is a number that is computed, or none.
pub(super) open spec fn is_numeric(m: Meant) -> bool {
    m.ty is Num && (m.v is Int || m.v is Real || m.v is Missing)
}

/// `atan2`.
pub(super) proof fn lemma_two_given(args: Seq<Meant>, written: Seq<Expr>)
    requires
        args.len() == 2,
    ensures
        given("atan2"@, args, written) == Some(of_doubles(RealFunction::Atan2, args[0], args[1])),
        is_numeric(of_doubles(RealFunction::Atan2, args[0], args[1])),
{
    letters!["tonumber" "round" "abs" "floor" "ceil" "ceiling" "ln" "log" "sqrt" "sin" "cos" "tan"
        "asin" "acos" "atan" "atan2"];
}

/// `pi()`.
pub(super) proof fn lemma_pi_given(args: Seq<Meant>, written: Seq<Expr>)
    requires
        args.len() == 0,
    ensures
        given("pi"@, args, written) == Some(made_number(real_value(314159265358, 100_000_000_000))),
{
    letters!["tonumber" "round" "abs" "floor" "ceil" "ceiling" "ln" "log" "sqrt" "sin" "cos" "tan"
        "asin" "acos" "atan" "atan2" "pi"];
}

// ---- What a call is
/// Whether a term is worth what the meaning gives of a call at every row, and that is a number.
pub(super) open spec fn is_worth_given(
    me: Lowering,
    table: Table,
    of: Expr,
    call: (Text, Seq<Expr>),
    r: Val,
) -> bool {
    forall|on: On, w: World, at: Scope| #[trigger]
        asked(me, table, on, w, at) && told_reach(on, of) ==> {
            let made = given(call.0, call.1.map_values(|e: Expr| told_made(on, e)), call.1);
            made is Some && is_numeric(made->0) && plainly(r.term.formal()) && worth(
                w,
                r.term,
                at,
                made->0.v,
            )
        }
}

/// A call of one of them, by a term that is worth what it gives.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_number_said(
    me: Lowering,
    table: Table,
    of: Expr,
    call: (Text, Seq<Expr>),
    r: Val,
)
    requires
        calls_it(of, call.0, call.1),
        is_number_call(call.0, call.1),
        told_covered(table.layout(me.elements()), of) ==> is_worth_given(me, table, of, call, r),
        r.kind is Num,
        !r.list,
        r.types == types_of(Kind::Num),
        r.whole_of is None,
        r.check.says() == Checked::Num,
    ensures
        made_said(me, table, of, Made::Value(r)),
{
    hide(given);
    hide(is_number_call);
    hide(call_made);
    let (name, args) = call;
    let cols = table.layout(me.elements());
    if told_covered(cols, of) {
        lemma_call_known(cols, of, name, args);
        lemma_call_checked(of, name, args);
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies told_val(
            r,
            w,
            at,
            told_made(on, of),
        ) && !(told_made(on, of).ty is Bool) by {
            let values = args.map_values(|e: Expr| told_made(on, e));
            let made = given(name, values, args)->0;
            assert(is_computed(name)) by {
                reveal(is_number_call);
            }
            lemma_given(on, name, values, args);
            lemma_call_is(on, of, name, args);
            assert(listed(made.v) =~= seq![made.v]);
            assert(known(on.cols, of).kind is Num) by {
                reveal(told_known);
            }
            lemma_held_settled(on.cols, of, made, false);
        }
    }
}

/// The same of a function of one number.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_one_said(
    me: Lowering,
    table: Table,
    of: Expr,
    how: How,
    call: (Text, Seq<Expr>),
    x: Val,
    r: Val,
)
    requires
        calls_it(of, call.0, call.1),
        how.names(call.0, call.1),
        super::value_said(me, table, call.1[0], x),
        forall|w: World, at: Scope, a: Meant| #[trigger]
            told_val(x, w, at, a) && in_64(a) && how.reached(a) ==> plainly(r.term.formal())
                && worth(w, r.term, at, how.gives(a)->0.v),
        r.kind is Num,
        !r.list,
        r.types == types_of(Kind::Num),
        r.whole_of is None,
        r.check.says() == Checked::Num,
    ensures
        made_said(me, table, of, Made::Value(r)),
{
    hide(given);
    hide(is_number_call);
    hide(rounded_count);
    let (name, args) = call;
    let cols = table.layout(me.elements());
    let none = args.map_values(|e: Expr| arbitrary::<Meant>());
    lemma_how_gives(how, name, none, args);
    if told_covered(cols, of) {
        assert(args.len() > 0);
        lemma_argument_taken(cols, of, name, args, 0);
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies ({
            let made = given(name, args.map_values(|e: Expr| told_made(on, e)), args);
            made is Some && is_numeric(made->0) && plainly(r.term.formal()) && worth(
                w,
                r.term,
                at,
                made->0.v,
            )
        }) by {
            let values = args.map_values(|e: Expr| told_made(on, e));
            let a = told_made(on, args[0]);
            assert(values[0] == a);
            lemma_reach_part(on, of, 0);
            lemma_reach_numbers(on, of);
            lemma_how_gives(how, name, values, args);
            assert(told_val(x, w, at, a));
            lemma_gives_number(how, x, w, at, a);
        }
    }
    lemma_number_said(me, table, of, call, r);
}

} // verus!
