//! What is said of `replace`, `split` and `in` is said of some of their calls.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::called_said::calls_it;
#[cfg(verus_keep_ghost)]
use super::included::is_in;
#[cfg(verus_keep_ghost)]
use super::parted::is_split;
#[cfg(verus_keep_ghost)]
use super::replaced_said::{is_replace, takes_each};
#[cfg(verus_keep_ghost)]
use super::taking::lemma_word_taken;
#[cfg(verus_keep_ghost)]
use super::{checked, is_covered, told_condition, told_covered};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::Layout;
#[cfg(verus_keep_ghost)]
use crate::spl::plain::{Expr, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::among;
use vstd::prelude::*;

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// The names that the type check knows.
#[cfg(verus_keep_ghost)]
macro_rules! names {
    () => {
        letters!["isnull" "isnotnull" "isnum" "isstr" "like" "nullif" "if" "case" "validate" "mvfilter"
            "mvmap" "len" "length" "lower" "upper" "md5" "sha1" "sha256" "sha512" "urldecode" "mvcount"
            "mvdedup" "mvsort" "mvjoin" "substr" "replace" "split" "mvindex" "mvfind" "printf" "match"
            "cidrmatch" "mvappend" "mvzip" "abs" "ceil" "ceiling" "floor" "ln" "log" "sqrt" "exp" "pow"
            "round" "sin" "cos" "tan" "asin" "acos" "atan" "atan2" "bit_and" "bit_or" "bit_xor" "trim"
            "ltrim" "rtrim" "tonumber" "tostring" "strftime" "min" "max" "coalesce" "ifnull" "exact"
            "sigfig" "isint" "isbool" "isdouble" "ismv" "strptime" "relative_time" "now" "time" "pi"
            "random" "null" "true" "false" "in" "searchmatch"]
    };
}

verus! {

/// `replace(a, "b", "")` and `replace(a, "b", "x")` are covered, and take a text whatever `a`
/// holds.
#[verifier::spinoff_prover]
proof fn check_replace(cols: Layout, of: Expr, args: Seq<Expr>)
    requires
        calls_it(of, "replace"@, args),
        args.len() == 3,
        args[0].says is Field,
        args[1].says matches Says::Text(p) && p@ == "b"@,
        args[2].says matches Says::Text(q) && (q@ == ""@ || q@ == "x"@),
    ensures
        is_replace("replace"@, args),
        told_covered(cols, of),
        !told_condition(of),
{
    hide(is_replace);
    names!();
    check_written(args);
    reveal(told_covered);
    reveal(told_condition);
    assert forall|i: int| 0 <= i < args.len() implies is_covered(#[trigger] args[i]) && !checked(
        args[i],
    ).1 && !told_condition(args[i]) by {
        assert(i == 0 || i == 1 || i == 2);
    }
}

/// `split(a, "b")` is covered.
#[verifier::spinoff_prover]
proof fn check_split(cols: Layout, of: Expr, args: Seq<Expr>)
    requires
        calls_it(of, "split"@, args),
        args.len() == 2,
        args[0].says is Field,
        args[1].says matches Says::Text(p) && p@ == "b"@,
    ensures
        is_split("split"@, args),
        told_covered(cols, of),
        !told_condition(of),
{
    names!();
    letters!["b"];
    reveal(told_covered);
    reveal(told_condition);
    assert forall|i: int| 0 <= i < args.len() implies is_covered(#[trigger] args[i]) && !checked(
        args[i],
    ).1 && !told_condition(args[i]) by {
        assert(i == 0 || i == 1);
    }
}

/// `in(a, "b", c)` is covered, and is a condition.
#[verifier::spinoff_prover]
proof fn check_in(cols: Layout, of: Expr, args: Seq<Expr>)
    requires
        calls_it(of, "in"@, args),
        args.len() == 3,
        args[0].says is Field,
        args[1].says matches Says::Text(p) && p@ == "b"@,
        args[2].says is Field,
    ensures
        is_in("in"@, args),
        told_covered(cols, of),
        told_condition(of),
{
    names!();
    reveal(told_covered);
    reveal(told_condition);
    assert forall|i: int| 0 <= i < args.len() implies is_covered(#[trigger] args[i]) && !checked(
        args[i],
    ).1 && !told_condition(args[i]) by {
        assert(i == 0 || i == 1 || i == 2);
    }
}

/// `b` takes a character in each match.
proof fn check_taken()
    ensures
        takes_each("b"@),
{
    letters!["b"];
    reveal(among);
    lemma_word_taken("b"@);
}

/// What it writes is what is proved.
#[verifier::spinoff_prover]
proof fn check_written(args: Seq<Expr>)
    requires
        args.len() == 3,
        args[1].says matches Says::Text(p) && p@ == "b"@,
        args[2].says matches Says::Text(q) && (q@ == ""@ || q@ == "x"@),
    ensures
        is_replace("replace"@, args),
{
    check_taken();
    letters!["b" "" "(?<=" "(?<!" "\\b" "\\B" "\\A" "\\G" "\\K" "*?" "??" "}?" "(?!$" "(|" "(?:|" "||" "|"
        "(?=" "(?!"];
}

} // verus!
