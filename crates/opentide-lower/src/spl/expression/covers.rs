//! What is said of an expression is said of some: each kind that `is_covered` names has
//! expressions that Splunk's type check takes too, and what is asked of a row is no more than
//! what it is written as. A definition here that is emptied fails these.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::addresses::{unpadded, writes_plainly};
#[cfg(verus_keep_ghost)]
use super::called_said::{asks_one, calls_it};
#[cfg(verus_keep_ghost)]
use super::points::has_no_infinite;
#[cfg(verus_keep_ghost)]
use super::reach::{negates, reaches, told_reach};
#[cfg(verus_keep_ghost)]
use super::texts_said::place_written;
#[cfg(verus_keep_ghost)]
use super::{
    Meant, answers_as_splunk, answers_no_span, asked, checked, cut_free, fields_as_splunk,
    is_covered, meaning, told_condition, told_covered,
};
#[cfg(verus_keep_ghost)]
use crate::called::lemma_find;
#[cfg(verus_keep_ghost)]
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::Layout;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::conditions::{address, octet};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::lists::reads;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::text_given;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::Ty;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::operators::{bound, folded, terms_joined};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::typing::join_type;
#[cfg(verus_keep_ghost)]
use crate::spl::plain::{Expr, Join, Says};
#[cfg(verus_keep_ghost)]
use crate::spl::table::Table;
#[cfg(verus_keep_ghost)]
use opentide_semantics::address::read_network;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Env, Reply, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{
    admits, an_answer, blank, lemma_some_environment_is_admitted, may_answer, must_agree, nowhere,
    vouched,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Module;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, find, leading, read_number, split};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, listed, one};
use vstd::prelude::*;

verus! {

/// A field, a text, a number and a macro nobody gave are covered, whatever they are.
proof fn check_one_value(cols: Layout, of: Expr)
    requires
        of.says is Field || of.says is Text || of.says is Number || of.says is Macro,
    ensures
        told_covered(cols, of),
        !told_condition(of),
{
    reveal(told_covered);
    reveal(told_condition);
}

/// So is a name with no point.
proof fn check_name(cols: Layout, of: Expr)
    requires
        of.says matches Says::Name(name) && name@ == "user"@,
    ensures
        told_covered(cols, of),
{
    reveal(told_covered);
    reveal_strlit("user");
}

/// Two fields compared, by any sign, and a field beside a text.
proof fn check_comparison(cols: Layout, of: Expr)
    requires
        of.says matches Says::Compare(_, _, a, b) && a.says is Field && (b.says is Field
            || b.says is Text),
    ensures
        told_covered(cols, of),
        told_condition(of),
{
    reveal(told_covered);
    reveal(told_condition);
    if let Says::Compare(_, _, a, b) = of.says {
        check_one_value(cols, *a);
        check_one_value(cols, *b);
    }
}

/// `AND` and `OR` of conditions that are covered.
proof fn check_all_or_any(cols: Layout, of: Expr)
    requires
        of.says is All || of.says is Any,
        match of.says {
            Says::All(parts) => forall|i: int|
                0 <= i < parts@.len() ==> told_covered(cols, #[trigger] parts@[i])
                    && told_condition(parts@[i]),
            Says::Any(parts) => forall|i: int|
                0 <= i < parts@.len() ==> told_covered(cols, #[trigger] parts@[i])
                    && told_condition(parts@[i]),
            _ => false,
        },
    ensures
        told_covered(cols, of),
{
    reveal(told_covered);
    reveal(told_condition);
}

/// `NOT` of a comparison, and `XOR` of two conditions.
proof fn check_not_and_xor(cols: Layout, of: Expr)
    requires
        match of.says {
            Says::Not(a) => told_covered(cols, *a) && told_condition(*a) && !(a.says is Not),
            Says::Xor(a, b) => told_covered(cols, *a) && told_condition(*a) && told_covered(
                cols,
                *b,
            ) && told_condition(*b),
            _ => false,
        },
    ensures
        told_covered(cols, of),
{
    reveal(told_covered);
    reveal(told_condition);
}

/// What is asked of a place is this and no more.
proof fn check_asked(me: Lowering, table: Table, on: meaning::On, w: World, at: Scope)
    ensures
        asked(me, table, on, w, at) == (me.fits(table, on, w, at) && me.timely(on, w)
            && answers_as_splunk(on.env) && fields_as_splunk(on) && answers_no_span(on.env)),
        cut_free(me, me),
{
}

/// A sign before a field or a number is covered.
proof fn check_minus(cols: Layout, of: Expr)
    requires
        of.says matches Says::Minus(a) && (a.says is Field || a.says is Number),
    ensures
        told_covered(cols, of),
        !told_condition(of),
{
    reveal(told_covered);
    reveal(told_condition);
    if let Says::Minus(a) = of.says {
        assert(is_covered(*a));
        let _ = checked(*a);
    }
}

/// So is `x IN (a)` with a field, a number or a text, `` x IN `m` `` and `x LIKE "a%"`.
proof fn check_ones(cols: Layout, of: Expr)
    requires
        match of.says {
            Says::Among(x, items) => x.says is Field && items@.len() == 1 && (items@[0].says is Text
                || items@[0].says is Number || items@[0].says is Field),
            Says::AmongMacro(x, _) => x.says is Field,
            Says::Like(x, pattern) => x.says is Field && pattern.says is Text,
            _ => false,
        },
    ensures
        told_covered(cols, of),
        told_condition(of),
{
    reveal(told_covered);
    reveal(told_condition);
    match of.says {
        Says::Among(x, items) => {
            assert(is_covered(*x) && is_covered(items@[0]));
            assert(!checked(*x).1 && !checked(items@[0]).1);
        },
        Says::AmongMacro(x, _) => {
            assert(is_covered(*x));
            assert(!checked(*x).1);
        },
        Says::Like(x, pattern) => {
            assert(is_covered(*x));
            assert(checked(*x).0 is Field && checked(*pattern).0 is Str);
        },
        _ => {},
    }
}

/// So are `isnull(x)` and the others of one argument, with a field; `like(x, "a%")` and `nullif(x, "a")`.
#[verifier::spinoff_prover]
proof fn check_calls(cols: Layout, of: Expr)
    requires
        of.says matches Says::Call(name, args) && args@.len() > 0 && args@[0].says is Field && ((
        args@.len() == 1 && asks_one(name@)) || (args@.len() == 2 && args@[1].says is Text && (name@
            == "like"@ || name@ == "nullif"@))),
    ensures
        told_covered(cols, of),
{
    letters!["isnull" "isnotnull" "isnum" "isstr" "like" "nullif" "if" "case" "validate" "mvfilter"
        "mvmap" "len" "length" "lower" "upper" "md5" "sha1" "sha256" "sha512" "urldecode" "mvcount"
        "mvdedup" "mvsort" "mvjoin" "substr" "replace" "split" "mvindex" "mvfind" "printf" "match"
        "cidrmatch" "mvappend" "mvzip" "abs" "ceil" "ceiling" "floor" "ln" "log" "sqrt" "exp" "pow"
        "round" "sin" "cos" "tan" "asin" "acos" "atan" "atan2" "bit_and" "bit_or" "bit_xor" "trim"
        "ltrim" "rtrim" "tonumber" "tostring" "strftime" "min" "max" "coalesce" "ifnull" "exact"
        "sigfig" "isint" "isbool" "isdouble" "ismv" "strptime" "relative_time" "now" "time" "pi"
        "random" "null" "true" "false"];
    reveal(told_covered);
    if let Says::Call(name, args) = of.says {
        assert forall|i: int| 0 <= i < args@.len() implies is_covered(#[trigger] args@[i])
            && !checked(args@[i]).1 && (checked(args@[i]).0 is Field || checked(
            args@[i],
        ).0 is Str) by {
            assert(i == 0 || i == 1);
        }
    }
}

/// So are `true()` and `false()`, and what asks whether such a call is there: `isnull(true())`.
#[verifier::spinoff_prover]
proof fn check_decided(cols: Layout, of: Expr)
    requires
        calls_it(of, "true"@, Seq::empty()) || calls_it(of, "false"@, Seq::empty()) || (
        of.says matches Says::Call(name, args) && name@ == "isnull"@ && args@.len() == 1 && (
        calls_it(args@[0], "true"@, Seq::empty()) || calls_it(args@[0], "false"@, Seq::empty()))),
    ensures
        told_covered(cols, of),
        told_condition(of),
{
    letters!["isnull" "isnotnull" "isnum" "isstr" "like" "nullif" "if" "case" "validate" "mvfilter"
        "mvmap" "coalesce" "ifnull" "null" "true" "false"];
    reveal(told_covered);
    reveal(told_condition);
    if let Says::Call(name, args) = of.says {
        if args@.len() == 1 {
            assert(is_covered(args@[0]));
            assert(!checked(args@[0]).1);
        }
    }
}

/// So are the calls that choose, of fields and a comparison of two: `if(a=b,c,d)`,
/// `case(a=b,c)`, `validate(a=b,c)`, `coalesce(a,b)` and `ifnull(a,b)`, and `null()`.
#[verifier::spinoff_prover]
proof fn check_choices(cols: Layout, of: Expr)
    requires
        of.says matches Says::Call(name, args) && {
            ||| args@.len() == 0 && name@ == "null"@
            ||| args@.len() == 2 && args@[1].says is Field && args@[0].says is Field && (name@
                == "coalesce"@ || name@ == "ifnull"@)
            ||| args@.len() == 2 && args@[1].says is Field && is_two(args@[0]) && (name@ == "case"@
                || name@ == "validate"@)
            ||| args@.len() == 3 && name@ == "if"@ && is_two(args@[0]) && args@[1].says is Field
                && args@[2].says is Field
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
    reveal(told_covered);
    reveal(told_condition);
    if let Says::Call(name, args) = of.says {
        assert forall|i: int| 0 <= i < args@.len() implies is_covered(#[trigger] args@[i])
            && !checked(args@[i]).1 && (args@[i].says is Field ==> checked(args@[i]).0 is Field)
            && (is_two(args@[i]) ==> checked(args@[i]).0 is Bool) by {
            assert(i == 0 || i == 1 || i == 2);
            if let Says::Compare(_, _, a, b) = args@[i].says {
                assert(is_covered(*a) && is_covered(*b));
                assert(checked(*a).0 is Field && checked(*b).0 is Field);
            }
        }
    }
}

/// So are the functions that are only a box, of fields: `isarray(a)`, a condition, and
/// `printf(a,b)`, a value.
#[verifier::spinoff_prover]
proof fn check_boxes(cols: Layout, of: Expr)
    requires
        of.says matches Says::Call(name, args) && {
            ||| name@ == "isarray"@ && args@.len() == 1 && args@[0].says is Field
            ||| name@ == "printf"@ && args@.len() == 2 && args@[0].says is Field
                && args@[1].says is Field
        },
    ensures
        told_covered(cols, of),
        (of.says matches Says::Call(name, _) && name@ == "isarray"@) <==> told_condition(of),
{
    hide(super::boxed_calls::boxed_name);
    letters!["isnull" "isnotnull" "isnum" "isstr" "like" "nullif" "if" "case" "validate" "mvfilter"
        "mvmap" "len" "length" "lower" "upper" "md5" "sha1" "sha256" "sha512" "urldecode" "mvcount"
        "mvdedup" "mvsort" "mvjoin" "substr" "replace" "split" "mvindex" "mvfind" "printf" "match"
        "cidrmatch" "mvappend" "mvzip" "abs" "ceil" "ceiling" "floor" "ln" "log" "sqrt" "exp" "pow"
        "round" "sin" "cos" "tan" "asin" "acos" "atan" "atan2" "bit_and" "bit_or" "bit_xor" "trim"
        "ltrim" "rtrim" "tonumber" "tostring" "strftime" "min" "max" "coalesce" "ifnull" "exact"
        "sigfig" "isint" "isbool" "isdouble" "ismv" "strptime" "relative_time" "now" "time" "pi"
        "random" "null" "true" "false" "isarray" "isjson" "isobject" "json_has_key_exact" "in"
        "searchmatch"];
    reveal(told_covered);
    reveal(told_condition);
    if let Says::Call(name, args) = of.says {
        assert(super::boxed_calls::boxed_name(name@)) by {
            reveal(super::boxed_calls::boxed_name);
        }
        assert forall|i: int| 0 <= i < args@.len() implies is_covered(#[trigger] args@[i])
            && !checked(args@[i]).1 && !told_condition(args@[i]) && checked(
            args@[i],
        ).0 is Field by {
            assert(i == 0 || i == 1);
        }
        assert(super::boxed_calls::is_boxed_call(name@, args@));
        assert(super::called_said::is_proved_call(name@, args@));
        assert(is_covered(of));
        assert(!checked(of).1);
    }
}

/// So are the functions of texts, of a field: `len(a)` and the others of one argument,
/// `trim(a,"x")`, `substr(a,2)` and `substr(a,2,3)`.
#[verifier::spinoff_prover]
proof fn check_texts(cols: Layout, of: Expr)
    requires
        of.says matches Says::Call(name, args) && args@.len() > 0 && args@[0].says is Field && {
            ||| args@.len() == 1 && (name@ == "len"@ || name@ == "length"@ || name@ == "lower"@
                || name@ == "upper"@ || name@ == "sha256"@ || name@ == "trim"@ || name@
                == "tostring"@)
            ||| args@.len() == 2 && name@ == "rtrim"@ && args@[1].says is Text
            ||| args@.len() == 2 && name@ == "substr"@ && is_two_written(args@[1])
            ||| args@.len() == 3 && name@ == "substr"@ && is_two_written(args@[1])
                && is_two_written(args@[2])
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
    reveal(told_covered);
    reveal(told_condition);
    if let Says::Call(name, args) = of.says {
        assert forall|i: int| 0 <= i < args@.len() implies is_covered(#[trigger] args@[i])
            && !checked(args@[i]).1 && !told_condition(args@[i]) by {
            assert(i == 0 || i == 1 || i == 2);
        }
    }
}

/// So are `match(a,p)` with a pattern that a module reads, and `cidrmatch(n,a)` with a
/// network that one reads or a text without a slash.
#[verifier::spinoff_prover]
proof fn check_match_and_cidrmatch(cols: Layout, of: Expr)
    requires
        of.says matches Says::Call(name, args) && args@.len() == 2 && {
            ||| name@ == "match"@ && args@[0].says is Field && (args@[1].says matches Says::Text(p)
                && reads(p@))
            ||| name@ == "cidrmatch"@ && args@[1].says is Field && (
            args@[0].says matches Says::Text(n) && (n@.contains('/') ==> read_network(n@) is Some))
        },
    ensures
        told_covered(cols, of),
        told_condition(of),
{
    hide(reads);
    hide(read_network);
    letters!["isnull" "isnotnull" "isnum" "isstr" "like" "nullif" "if" "case" "validate" "mvfilter"
        "mvmap" "match" "cidrmatch" "coalesce" "ifnull" "null" "true" "false" "len" "length"
        "lower" "upper" "md5" "sha1" "sha256" "sha512" "trim" "ltrim" "rtrim" "substr" "tostring"];
    reveal(told_covered);
    reveal(told_condition);
    if let Says::Call(name, args) = of.says {
        assert forall|i: int| 0 <= i < args@.len() implies is_covered(#[trigger] args@[i])
            && !checked(args@[i]).1 && !told_condition(args@[i]) by {
            assert(i == 0 || i == 1);
        }
    }
}

/// A text whose second character is its first point has one character before it.
proof fn lemma_one_before(s: Seq<char>)
    requires
        s.len() > 2,
        s[0] != '.',
        s[1] == '.',
    ensures
        split(s, "."@) == seq![seq![s[0]]] + split(s.skip(2), "."@),
{
    reveal_strlit(".");
    assert("."@ =~= seq!['.']);
    lemma_find(s, '.', 0);
    assert(s.take(1) =~= seq![s[0]]);
    assert(s.skip(1 + "."@.len() as int) =~= s.skip(2));
}

/// An ordinary address is one that a module reads as Splunk does: 1.2.3.4 as a text.
proof fn check_an_address(a: Meant)
    requires
        a.v == Value::Str("1.2.3.4"@),
        a.ty is Field,
    ensures
        writes_plainly(a),
        text_given(a) == Some("1.2.3.4"@),
        address("1.2.3.4"@) == Some(Some((false, 0x102_0304nat))),
{
    reveal_strlit("1.2.3.4");
    reveal_strlit(".");
    let s = "1.2.3.4"@;
    let (s2, s3, s4) = (s.skip(2), s.skip(2).skip(2), s.skip(2).skip(2).skip(2));
    lemma_one_before(s);
    lemma_one_before(s2);
    lemma_one_before(s3);
    assert("."@ =~= seq!['.']);
    assert(s4 =~= seq!['4']);
    lemma_find(s4, '.', 0);
    assert(split(s4, "."@) == seq![s4]);
    let p = split(s, "."@);
    assert(p =~= seq![seq!['1'], seq!['2'], seq!['3'], seq!['4']]);
    assert forall|i: int| 0 <= i < 4 implies octet(#[trigger] p[i]) && digits_value(p[i]) == i + 1
        && unpadded(p[i]) by {
        reveal_with_fuel(leading, 3);
        reveal_with_fuel(digits_value, 3);
        assert(p[i].skip(1) =~= Seq::empty());
        assert(p[i].drop_last() =~= Seq::empty());
    }
    assert(octet(p[0]) && octet(p[1]) && octet(p[2]) && octet(p[3]));
}

/// Whether an expression is a whole number that is written, 2.
pub(super) open spec fn is_two_written(of: Expr) -> bool {
    of.says is Number && place_written(of) == Some(2int)
}

/// Whether an expression compares two fields.
pub(super) open spec fn is_two(of: Expr) -> bool {
    of.says matches Says::Compare(_, _, a, b) && a.says is Field && b.says is Field
}

/// So is a name with a point.
proof fn check_name_with_points(cols: Layout, of: Expr)
    requires
        of.says matches Says::Name(name) && name@ == "a.b"@,
    ensures
        told_covered(cols, of),
        !told_condition(of),
{
    reveal(told_covered);
    reveal(told_condition);
    if let Says::Name(name) = of.says {
        check_points(name@);
    }
}

/// So is a chain: `a+"x"`, `a . b` and `7%a`.
#[verifier::spinoff_prover]
proof fn check_chain(cols: Layout, of: Expr, join: Join, a: Expr, b: Expr)
    requires
        of.says matches Says::Chain(first, rest) && *first == a && rest@ == seq![(join, b)],
        a.says is Field && (join is Plus || join is Point) && (b.says is Field || b.says is Text)
            || a.says is Number && join is Modulo && b.says is Field,
    ensures
        told_covered(cols, of),
        !told_condition(of),
{
    reveal(told_covered);
    reveal(told_condition);
    if let Says::Chain(first, rest) = of.says {
        assert(rest@[0] == (join, b));
        assert(is_covered(*first));
        assert(is_covered(rest@[0].1));
        assert(is_covered(of));
        lemma_checked_once(of, join, a, b);
    }
}

/// The type of a chain of two.
#[verifier::spinoff_prover]
proof fn lemma_checked_once(of: Expr, join: Join, a: Expr, b: Expr)
    requires
        of.says matches Says::Chain(first, rest) && *first == a && rest@ == seq![(join, b)],
    ensures
        checked(of) == join_type(join, checked(a), checked(b)),
{
    hide(join_type);
    reveal_with_fuel(terms_joined, 2);
    reveal_with_fuel(folded, 2);
    reveal_with_fuel(bound, 2);
}

/// `b` reads as no number, so `a.b` has none that is past every double.
proof fn check_points(name: Seq<char>)
    requires
        name == "a.b"@,
    ensures
        has_no_infinite(name),
{
    reveal_strlit("a.b");
    reveal_strlit(".");
    let parts = split(name, "."@);
    lemma_find(name, '.', 0);
    assert("."@ =~= seq!['.']);
    let after = name.skip(2);
    assert(after =~= seq!['b']);
    lemma_find(after, '.', 0);
    assert(name[0] == 'a' && name[1] == '.' && name[2] == 'b');
    assert(find(name, "."@, 0) == Some(1nat));
    assert(name.skip(1 + "."@.len() as int) =~= after);
    assert(split(after, "."@) == seq![after]);
    assert(parts =~= seq![name.take(1), after]);
    assert(parts.skip(1) =~= seq![after]);
    assert(read_number(after) is None) by {
        reveal(read_number);
    }
}

/// What a row must hold is what a small one does: 7 and 2 with any join between them.
proof fn check_reach(join: Join, a: Meant, b: Meant)
    requires
        a == (Meant { v: Value::Int(7), ty: Ty::Num }),
        b == (Meant { v: Value::Int(2), ty: Ty::Num }),
    ensures
        reaches(join, a, b),
        negates(a),
        !negates(Meant { v: Value::Int(i64::MIN as int), ty: Ty::Num }),
{
    assert(one(a.v) == a.v && one(b.v) == b.v);
}

/// An expression that computes nothing asks nothing of the numbers.
pub(in crate::spl) proof fn check_no_reach(on: meaning::On, of: Expr)
    requires
        of.says is Field || of.says is Text || of.says is Number || of.says is Name,
    ensures
        told_reach(on, of),
{
    reveal(told_reach);
}

/// Some environment that every module admits answers as Splunk does, and with no length of
/// time, so the theorem is not of no environment.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub(in crate::spl) proof fn check_some_environment(m: Module)
    ensures
        exists|e: Env| admits(m, e) && #[trigger] answers_as_splunk(e) && answers_no_span(e),
{
    let e = Env {
        boxes: |a: Ask|
            if a.call.holds is None {
                Reply::Gives(Value::Missing)
            } else {
                Reply::Gives(an_answer(m, a.call.holds))
            },
        ..blank()
    };
    lemma_some_environment_is_admitted(m);
    assert forall|holds: Option<Box<opentide_semantics::module::Predicate>>|
        holds is Some implies may_answer(m, holds, #[trigger] an_answer(m, holds)) by {
        if holds is Some {
            let p = holds->Some_0;
            if exists|v: Value| #[trigger] vouched(nowhere(m), *p, v) {
                let v = choose|v: Value| #[trigger] vouched(nowhere(m), *p, v);
                assert(may_answer(m, holds, v));
            } else {
                assert(may_answer(m, holds, Value::Missing));
            }
        }
    }
    assert(may_answer(m, None, Value::Missing));
    assert forall|a: Ask| #[trigger] (e.boxes)(a) is Gives implies may_answer(
        m,
        a.call.holds,
        (e.boxes)(a)->Gives_0,
    ) by {}
    assert forall|a: Ask, b: Ask| #![trigger (e.boxes)(a), (e.boxes)(b)] must_agree(a, b) implies (
    e.boxes)(a) == (e.boxes)(b) by {}
    assert(admits(m, e));
    assert(listed(Value::Missing) == seq![Value::Missing]);
    assert(answers_as_splunk(e));
    assert(answers_no_span(e));
}

} // verus!
