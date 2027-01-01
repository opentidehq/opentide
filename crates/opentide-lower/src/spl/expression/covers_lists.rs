//! What is said of the functions of lists and of times is said of some calls, as `covers` shows of the other
//! kinds. A definition there that is emptied fails these.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::covers::is_two_written;
#[cfg(verus_keep_ghost)]
use super::looked_said::{goes_through, is_the_field, lemma_the_field, looks_alone, reads_only};
#[cfg(verus_keep_ghost)]
use super::moved_said::{last_time, moves_alike, reads_same};
#[cfg(verus_keep_ghost)]
use super::timed_said::time_held;
#[cfg(verus_keep_ghost)]
use super::{Meant, checked, is_covered, told_condition, told_covered, told_known};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::lists::reads;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::times::{in_module, modified, time_written};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::terms::{Unit, run, to_second, unit};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::reads as reads_field;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::{Layout, On};
#[cfg(verus_keep_ghost)]
use crate::spl::plain::{Expr, Says};
#[cfg(verus_keep_ghost)]
use crate::spl::times::held;
#[cfg(verus_keep_ghost)]
use opentide_semantics::dated::is_format;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{fold, leading, read_number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// The functions of the values of a field: `mvcount(a)`, `mvsort(a)`, `mvdedup(a)`,
/// `mvindex(a,2)`, `mvindex(a,2,2)`, `mvjoin(a,"x")`, `mvfind(a,p)` with a pattern that a module
/// reads, `mvappend(a,b)`, `mvzip(a,b)` and `mvzip(a,b,"x")`.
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
            ||| args@.len() == 2 && name@ == "mvzip"@ && args@[1].says is Field
            ||| args@.len() == 3 && name@ == "mvzip"@ && args@[1].says is Field
                && args@[2].says is Text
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

/// `now()`, `relative_time(a,"-1d")` and `strptime(a,"x")`.
#[verifier::spinoff_prover]
proof fn check_moved(cols: Layout, of: Expr)
    requires
        of.says matches Says::Call(name, args) && {
            ||| name@ == "now"@ && args@.len() == 0
            ||| args@.len() == 2 && args@[0].says is Field && (args@[1].says matches Says::Text(m)
                && {
                ||| name@ == "relative_time"@ && m@ == "-1d"@
                ||| name@ == "strptime"@
            })
        },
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
    lemma_a_day();
    reveal(told_covered);
    reveal(told_condition);
    if let Says::Call(name, args) = of.says {
        assert forall|i: int| 0 <= i < args@.len() implies is_covered(#[trigger] args@[i])
            && !checked(args@[i]).1 && !told_condition(args@[i]) by {
            assert(i == 0 || i == 1);
        }
    }
}

/// `-1d` is one of the modifiers.
proof fn lemma_a_day()
    ensures
        "-1d"@.len() > 0,
        reads_same("-1d"@),
{
    letters!["-1d" "d"];
    let s = "-1d"@;
    let body = s.skip(1);
    assert(leading(body) == 1) by {
        reveal_with_fuel(leading, 3);
    }
    let word = body.skip(1);
    assert(run(word) == 1) by {
        reveal_with_fuel(run, 3);
    }
    assert(word.take(1) =~= "d"@);
    assert(unit("d"@) == Some(Unit::Days(1))) by {
        letters!["s" "sec" "secs" "second" "seconds" "m" "min" "mins" "minute" "minutes" "h" "hr"
            "hrs" "hour" "hours" "d"];
        assert(fold(Case::Ascii, "d"@) =~= "d"@);
    }
    assert(body.skip(2) =~= Seq::<char>::empty());
    assert(reads_same(Seq::<char>::empty()));
}

/// What a row must hold of `relative_time` is what a time from 1970 on does.
proof fn check_moved_time(on: On, a: Meant, modifier: Text, at: int)
    requires
        a.v == Value::Time(at),
        0 <= at < last_time(),
        modified(on, modifier, to_second(at)) == Some(at),
        held(on, modifier, to_second(at)),
    ensures
        moves_alike(on, a, modifier),
{
    hide(modified);
    hide(held);
    reveal(moves_alike);
    reveal(time_held);
    assert(one(a.v) == a.v);
}

/// `mvfilter(match(a,"x"))` and `mvmap(a,a)`.
#[verifier::spinoff_prover]
proof fn check_looked(cols: Layout, of: Expr, a: Text)
    requires
        of.says matches Says::Call(name, args) && {
            ||| args@.len() == 1 && name@ == "mvfilter"@ && is_found_in(args@[0], a)
            ||| args@.len() == 2 && name@ == "mvmap"@ && is_field(args@[0], a) && is_field(
                args@[1],
                a,
            )
        },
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
    if let Says::Call(name, args) = of.says {
        if name@ == "mvfilter"@ {
            lemma_found_in(cols, args@[0], a);
            lemma_the_field(args@[0], a);
        }
        assert(goes_through(name@, args@, a));
        reveal(told_covered);
        reveal(told_condition);
        assert forall|i: int| 0 <= i < args@.len() implies is_covered(#[trigger] args@[i])
            && !checked(args@[i]).1 by {
            assert(i == 0 || i == 1);
        }
    }
}

/// Whether an expression is this field.
spec fn is_field(of: Expr, name: Text) -> bool {
    of.says matches Says::Field(written) && written@ == name
}

/// Whether an expression is `match(a,"x")`.
spec fn is_found_in(of: Expr, name: Text) -> bool {
    of.says matches Says::Call(called, args) && called@ == "match"@ && args@.len() == 2 && is_field(
        args@[0],
        name,
    ) && (args@[1].says matches Says::Text(p) && reads(p@))
}

/// It is a condition, and reads that field alone.
#[verifier::spinoff_prover]
proof fn lemma_found_in(cols: Layout, of: Expr, name: Text)
    requires
        is_found_in(of, name),
    ensures
        is_covered(of),
        !checked(of).1,
        checked(of).0 is Bool,
        is_the_field(of, name),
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
    if let Says::Call(called, args) = of.says {
        assert(reads_field(args@[0], name));
        assert forall|i: int| 0 <= i < args@.len() implies is_covered(#[trigger] args@[i])
            && !checked(args@[i]).1 && reads_only(args@[i], name) by {
            assert(i == 0 || i == 1);
        }
    }
}

/// What a row must hold of `mvmap(a,a)` is what any outside of another such call does.
proof fn check_looks_alone(on: On, args: Seq<Expr>, a: Text)
    requires
        on.held == Map::<Text, Value>::empty(),
        args.len() == 2,
        is_field(args[1], a),
    ensures
        looks_alone(on, "mvmap"@, args, a),
{
    reveal(told_known);
}

} // verus!
