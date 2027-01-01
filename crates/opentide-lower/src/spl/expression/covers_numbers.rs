//! The functions of numbers are covered: each has a call that Splunk's type check takes, and
//! values of which something is said.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::numbers_said::{bit_held, digits_of, numbers_reached, of_bits, of_one_number};
#[cfg(verus_keep_ghost)]
use super::texts_said::place_written;
#[cfg(verus_keep_ghost)]
use super::{Meant, checked, is_covered, told_condition, told_covered};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::Layout;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::numbers::{bit_operand, candidates, has_blank, rounded_count};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::Ty;
#[cfg(verus_keep_ghost)]
use crate::spl::plain::{Expr, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, leading, read_number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, one};
use vstd::prelude::*;

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// Every name that the type check asks for.
#[cfg(verus_keep_ghost)]
macro_rules! names {
    () => { letters!["isnull" "isnotnull" "isnum" "isstr" "like" "nullif" "if" "case" "validate" "mvfilter"
        "mvmap" "len" "length" "lower" "upper" "md5" "sha1" "sha256" "sha512" "urldecode" "mvcount"
        "mvdedup" "mvsort" "mvjoin" "substr" "replace" "split" "mvindex" "mvfind" "printf" "match"
        "cidrmatch" "mvappend" "mvzip" "abs" "ceil" "ceiling" "floor" "ln" "log" "sqrt" "exp" "pow"
        "round" "sin" "cos" "tan" "asin" "acos" "atan" "atan2" "bit_and" "bit_or" "bit_xor" "trim"
        "ltrim" "rtrim" "tonumber" "tostring" "strftime" "min" "max" "coalesce" "ifnull" "exact"
        "sigfig" "isint" "isbool" "isdouble" "ismv" "strptime" "relative_time" "now" "time" "pi"
        "random" "null" "true" "false" "in" "isarray" "isjson" "isobject" "json_has_key_exact"
        "searchmatch"] };
}

verus! {

/// The functions of numbers, of a field: `tonumber(a)` and the others of one argument,
/// `round(a,2)`, `log(a,2)`, `atan2(a,b)`, `min(a,b)`, `max(a,b)`, `bit_and(a,b)` and its like and `pi()`; and `isint(a)`,
/// a condition.
#[verifier::spinoff_prover]
proof fn check_numbers(cols: Layout, of: Expr)
    requires
        of.says matches Says::Call(name, args) && {
            ||| args@.len() == 1 && of_one_number(name@) && args@[0].says is Field
            ||| args@.len() == 2 && (name@ == "round"@ || name@ == "log"@) && args@[0].says is Field
                && args@[1].says is Number && place_written(args@[1]) == Some(2int)
            ||| args@.len() == 2 && (name@ == "atan2"@ || name@ == "min"@ || name@ == "max"@
                || of_bits(name@)) && args@[0].says is Field && args@[1].says is Field
            ||| args@.len() == 0 && name@ == "pi"@
            ||| args@.len() == 1 && name@ == "isint"@ && args@[0].says is Field
        },
    ensures
        told_covered(cols, of),
        of.says matches Says::Call(name, _) && told_condition(of) == (name@ == "isint"@),
{
    names!();
    reveal(told_covered);
    reveal(told_condition);
    if let Says::Call(name, args) = of.says {
        assert forall|i: int| 0 <= i < args@.len() implies is_covered(#[trigger] args@[i])
            && !checked(args@[i]).1 && !told_condition(args@[i]) by {
            assert(i == 0 || i == 1);
        }
    }
}

/// A field of 7 is an operand of the bits.
#[verifier::spinoff_prover]
proof fn check_operand()
    ensures
        ({
            let a = Meant { v: Value::Str(seq!['7']), ty: Ty::Field };
            bit_operand(a) is Some && bit_held(a)
        }),
{
    let s = seq!['7'];
    let v = Value::Str(s);
    assert(one(v) == v);
    reveal_with_fuel(leading, 2);
    reveal_with_fuel(digits_value, 3);
    assert(s.skip(1) =~= Seq::empty());
    assert(s.drop_last() =~= Seq::empty());
    assert(read_number(s) == Some(Value::Int(7)));
    assert(!has_blank(s));
}

/// Something is said of `bit_and` of two of them.
#[verifier::spinoff_prover]
proof fn check_bits(written: Seq<Expr>)
    ensures
        ({
            let a = Meant { v: Value::Str(seq!['7']), ty: Ty::Field };
            numbers_reached("bit_and"@, seq![a, a], written)
        }),
{
    hide(bit_operand);
    hide(bit_held);
    names!();
    check_operand();
}

/// Something is said of `tonumber`, `abs`, `max` and `isint` of a field of 7, and of `round` of it.
#[verifier::spinoff_prover]
proof fn check_reached(written: Seq<Expr>)
    requires
        written.len() == 1,
    ensures
        ({
            let a = seq![Meant { v: Value::Str(seq!['7']), ty: Ty::Field }];
            &&& numbers_reached("tonumber"@, a, written)
            &&& numbers_reached("abs"@, a, written)
            &&& numbers_reached("max"@, a, written)
            &&& numbers_reached("isint"@, a, written)
            &&& numbers_reached("round"@, a, written)
        }),
{
    names!();
    let s = seq!['7'];
    let v = Value::Str(s);
    assert(one(v) == v);
    reveal_with_fuel(leading, 2);
    reveal_with_fuel(digits_value, 3);
    reveal_with_fuel(candidates, 3);
    assert(s.skip(1) =~= Seq::empty());
    assert(s.drop_last() =~= Seq::empty());
    assert(read_number(s) == Some(Value::Int(7)));
    assert(as_text(v) == Some(s));
    assert(rounded_count(Value::Int(7), 0) == Some(7int)) by (compute);
}

/// So it is of `tonumber` and `round` of a field that is not there.
#[verifier::spinoff_prover]
proof fn check_nothing_read(written: Seq<Expr>)
    requires
        digits_of(written) == 2,
    ensures
        numbers_reached("tonumber"@, seq![Meant { v: Value::Missing, ty: Ty::Field }], written),
        numbers_reached("round"@, seq![Meant { v: Value::Missing, ty: Ty::Field }], written),
{
    hide(rounded_count);
    names!();
    assert(one(Value::Missing) == Value::Missing);
}

} // verus!
