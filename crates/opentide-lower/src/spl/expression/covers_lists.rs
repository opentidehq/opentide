//! What is said of the functions of lists and of times is said of some calls, as `covers` shows of the other
//! kinds. A definition there that is emptied fails these.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::covers::is_two_written;
#[cfg(verus_keep_ghost)]
use super::timed_said::time_held;
#[cfg(verus_keep_ghost)]
use super::{Meant, checked, is_covered, told_condition, told_covered};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::Layout;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::lists::reads;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::times::{in_module, time_written};
#[cfg(verus_keep_ghost)]
use crate::spl::plain::{Expr, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::dated::is_format;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::read_number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, one};
use vstd::prelude::*;

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// The functions of the values of a field: `mvcount(a)`, `mvsort(a)`, `mvdedup(a)`,
/// `mvindex(a,2)`, `mvindex(a,2,2)`, `mvjoin(a,"x")`, `mvfind(a,p)` with a pattern that a module
/// reads, and `mvappend(a,b)`.
#[verifier::spinoff_prover]
proof fn check_lists(cols: Layout, of: Expr)
    requires
        of.says matches Says::Call(name, args) && args@.len() > 0 && args@[0].says is Field && {
            ||| args@.len() == 1 && (name@ == "mvcount"@ || name@ == "mvsort"@ || name@
                == "mvdedup"@)
            ||| args@.len() == 2 && name@ == "mvindex"@ && is_two_written(args@[1])
            ||| args@.len() == 3 && name@ == "mvindex"@ && is_two_written(args@[1])
                && is_two_written(args@[2])
            ||| args@.len() == 2 && name@ == "mvjoin"@ && args@[1].says is Text
            ||| args@.len() == 2 && name@ == "mvfind"@ && (args@[1].says matches Says::Text(p)
                && reads(p@))
            ||| args@.len() == 2 && name@ == "mvappend"@ && args@[1].says is Field
        },
    ensures
        told_covered(cols, of),
        !told_condition(of),
{
    hide(reads);
    letters!["isnull" "isnotnull" "isnum" "isstr" "like" "nullif" "if" "case" "validate" "mvfilter"
        "mvmap" "len" "length" "lower" "upper" "md5" "sha1" "sha256" "sha512" "urldecode" "mvcount"
        "mvdedup" "mvsort" "mvjoin" "substr" "replace" "split" "mvindex" "mvfind" "printf" "match"
        "cidrmatch" "mvappend" "mvzip" "abs" "ceil" "ceiling" "floor" "ln" "log" "sqrt" "exp" "pow"
        "round" "sin" "cos" "tan" "asin" "acos" "atan" "atan2" "bit_and" "bit_or" "bit_xor" "trim"
        "ltrim" "rtrim" "tonumber" "tostring" "strftime" "min" "max" "coalesce" "ifnull" "exact"
        "sigfig" "isint" "isbool" "isdouble" "ismv" "strptime" "relative_time" "now" "time" "pi"
        "random" "null" "true" "false"];
    reveal(told_covered);
    reveal(told_condition);
    if let Says::Call(name, args) = of.says {
        assert forall|i: int| 0 <= i < args@.len() implies is_covered(#[trigger] args@[i])
            && !checked(args@[i]).1 && !told_condition(args@[i]) by {
            assert(i == 0 || i == 1 || i == 2);
        }
    }
}

/// `strftime(a,f)` with a format that a module has.
#[verifier::spinoff_prover]
proof fn check_strftime(cols: Layout, of: Expr)
    requires
        of.says matches Says::Call(name, args) && args@.len() == 2 && name@ == "strftime"@
            && args@[0].says is Field && (args@[1].says matches Says::Text(f) && f@ == "%H"@),
    ensures
        told_covered(cols, of),
        !told_condition(of),
{
    letters!["isnull" "isnotnull" "isnum" "isstr" "like" "nullif" "if" "case" "validate" "mvfilter"
        "mvmap" "len" "length" "lower" "upper" "md5" "sha1" "sha256" "sha512" "urldecode" "mvcount"
        "mvdedup" "mvsort" "mvjoin" "substr" "replace" "split" "mvindex" "mvfind" "printf" "match"
        "cidrmatch" "mvappend" "mvzip" "abs" "ceil" "ceiling" "floor" "ln" "log" "sqrt" "exp" "pow"
        "round" "sin" "cos" "tan" "asin" "acos" "atan" "atan2" "bit_and" "bit_or" "bit_xor" "trim"
        "ltrim" "rtrim" "tonumber" "tostring" "strftime" "min" "max" "coalesce" "ifnull" "exact"
        "sigfig" "isint" "isbool" "isdouble" "ismv" "strptime" "relative_time" "now" "time" "pi"
        "random" "null" "true" "false"];
    reveal_strlit("%H");
    let f = "%H"@;
    assert(in_module(f) == f && is_format(f)) by {
        reveal_with_fuel(in_module, 2);
        reveal_with_fuel(opentide_semantics::dated::pieces, 2);
        reveal(is_format);
        assert(f.skip(2) =~= Seq::<char>::empty());
        assert(f.take(2) + Seq::<char>::empty() =~= f);
        assert(f.skip(1)[0] == 'H');
    }
    reveal(told_covered);
    reveal(told_condition);
    if let Says::Call(name, args) = of.says {
        assert forall|i: int| 0 <= i < args@.len() implies is_covered(#[trigger] args@[i])
            && !checked(args@[i]).1 && !told_condition(args@[i]) by {
            assert(i == 0 || i == 1);
        }
    }
}

/// What a row must hold of it is what a time, nothing, a text that is no number, and one that
/// writes a time do.
proof fn check_a_time(a: Meant, n: int)
    requires
        a.ty is Field || a.ty is Num,
        -9_000_000_000 < n < 9_000_000_000,
        ({
            ||| a.v is Missing
            ||| a.v is Time
            ||| a.ty is Num && a.v == Value::Int(n)
            ||| a.ty is Field && (a.v matches Value::Str(s) && (read_number(s) is None
                || time_written(s) && read_number(s) == Some(Value::Int(n))))
        }),
    ensures
        time_held(a),
{
    reveal(time_held);
    assert(one(a.v) == a.v);
}

} // verus!
