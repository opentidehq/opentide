//! What Splunk's type check refuses before it runs a search, and what is known of the
//! value of an expression before there is a row.
//!
//! Splunk gives each part of an expression a type before it runs, apart from the type a
//! value has when it runs ([`Ty`](super::Ty)). What is refused here is what 10.6.1 was
//! seen to refuse (#5244). Where the type of a part is not sure, nothing is refused.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::plain;
#[cfg(verus_keep_ghost)]
use super::super::super::table::{Column, Kind};
#[cfg(verus_keep_ghost)]
use super::super::{Layout, known_of};
#[cfg(verus_keep_ghost)]
use super::operators::{binds, chained};
#[cfg(verus_keep_ghost)]
use super::{is_condition, named, one_field, written_text, written_whole};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{read_number, split};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub(in crate::spl) use super::known::{answers_as_splunk, elements_held, lemma_known_holds};

verus! {

// ---- The types of the check
/// The type of a part before there is a row.
pub ghost enum Checked {
    /// A name: a field, of any type, but no condition (`if(n,..)` is refused).
    Field,
    /// Not sure.
    Any,
    /// A text.
    Str,
    /// A number.
    Num,
    /// A condition.
    Bool,
    /// `null()`.
    Null,
    /// The several texts of `split` and `mvzip`, which no sign, join or order takes.
    Several,
}

/// The type of one of several: the one they share; `null()` counts for none.
pub open spec fn either(a: Checked, b: Checked) -> Checked {
    if a is Null {
        b
    } else if b is Null || a == b {
        a
    } else {
        Checked::Any
    }
}

/// The type of one of the parts at `from`, `from + step`, and so on.
pub open spec fn one_of(types: Seq<Checked>, from: int, step: int) -> Checked
    decreases
            if from < types.len() {
                types.len() - from
            } else {
                0
            },
{
    if 0 <= from < types.len() && step > 0 {
        either(types[from], one_of(types, from + step, step))
    } else {
        Checked::Null
    }
}

/// What `AND`, `OR`, `XOR` and `NOT` refuse. Splunk runs `null() AND 1=1`.
pub open spec fn no_operand(t: Checked) -> bool {
    t is Field || t is Str || t is Num || t is Several
}

/// Where `if`, `case`, `validate` and `mvfilter` ask for a condition. Splunk refuses
/// `null()` there too.
pub open spec fn no_condition(t: Checked) -> bool {
    no_operand(t) || t is Null
}

/// Where a text is asked for.
pub open spec fn no_text(t: Checked) -> bool {
    t is Num || t is Bool || t is Null
}

/// Where a number is asked for.
pub open spec fn no_number(t: Checked) -> bool {
    t is Str || t is Bool || t is Null || t is Several
}

/// The type of two parts with a join between them, and whether that or a part is
/// refused.
pub(in crate::spl) open spec fn join_type(
    join: plain::Join,
    a: (Checked, bool),
    b: (Checked, bool),
) -> (Checked, bool) {
    let (x, y) = (a.0, b.0);
    let before = a.1 || b.1;
    if join is Point {
        // "The '.' operator only takes strings and numbers."
        let refused = x is Bool || x is Null || x is Several || y is Bool || y is Null
            || y is Several;
        (Checked::Str, before || refused)
    } else if join is Plus {
        // "'+' only takes two strings or two numbers."
        let refused = x is Bool || x is Null || x is Several || y is Bool || y is Null
            || y is Several || (x is Str && y is Num) || (x is Num && y is Str);
        let of = if x is Str || y is Str {
            Checked::Str
        } else if x is Num || y is Num {
            Checked::Num
        } else {
            Checked::Any
        };
        (of, before || refused)
    } else {
        (Checked::Num, before || no_number(x) || no_number(y))
    }
}

// ---- The functions
/// The functions whose value is a text, or several.
pub open spec fn gives_text(name: Text) -> bool {
    ||| name == "lower"@
    ||| name == "upper"@
    ||| name == "trim"@
    ||| name == "ltrim"@
    ||| name == "rtrim"@
    ||| name == "substr"@
    ||| name == "replace"@
    ||| name == "urldecode"@
    ||| name == "mvjoin"@
    ||| name == "mvindex"@
    ||| name == "mvdedup"@
    ||| name == "mvsort"@
    ||| name == "mvappend"@
    ||| name == "mvmap"@
    ||| name == "mvfilter"@
    ||| name == "tostring"@
    ||| name == "printf"@
    ||| name == "md5"@
    ||| name == "sha1"@
    ||| name == "sha256"@
    ||| name == "sha512"@
    ||| name
        == "strftime"@
    // Splunk: `validate(n=5,n,n=6,n)+1` is refused.
    ||| name == "validate"@
}

/// The functions whose arguments are numbers.
pub open spec fn takes_numbers(name: Text) -> bool {
    ||| name == "abs"@
    ||| name == "ceil"@
    ||| name == "ceiling"@
    ||| name == "floor"@
    ||| name == "ln"@
    ||| name == "log"@
    ||| name == "sqrt"@
    ||| name == "exp"@
    ||| name == "pow"@
    ||| name == "round"@
    ||| name == "sin"@
    ||| name == "cos"@
    ||| name == "tan"@
    ||| name == "asin"@
    ||| name == "acos"@
    ||| name == "atan"@
    ||| name == "atan2"@
    ||| name == "bit_and"@
    ||| name == "bit_or"@
    ||| name == "bit_xor"@
}

/// The functions whose value is a number.
pub open spec fn gives_number(name: Text) -> bool {
    ||| takes_numbers(name)
    ||| name == "len"@
    ||| name == "length"@
    ||| name == "mvcount"@
    ||| name == "mvfind"@
    ||| name == "tonumber"@
    ||| name == "pi"@
    ||| name == "now"@
    ||| name == "time"@
    ||| name == "relative_time"@
    ||| name == "strptime"@
    ||| name == "random"@
}

/// The functions whose first argument is a text.
pub open spec fn takes_text(name: Text) -> bool {
    ||| name == "len"@
    ||| name == "length"@
    ||| name == "lower"@
    ||| name == "upper"@
    ||| name == "md5"@
    ||| name == "sha1"@
    ||| name == "sha256"@
    ||| name == "sha512"@
    ||| name == "urldecode"@
    ||| name == "mvcount"@
    ||| name == "mvdedup"@
    ||| name == "mvsort"@
    ||| name == "mvjoin"@
    ||| name == "substr"@
    ||| name == "replace"@
    ||| name == "split"@
    ||| name == "mvindex"@
    ||| name == "mvfind"@
    ||| name == "printf"@
}

/// The functions whose every argument is a text.
pub open spec fn takes_texts(name: Text) -> bool {
    name == "like"@ || name == "match"@ || name == "cidrmatch"@ || name == "mvappend"@
}

/// The type of a call, by the types of its arguments.
pub open spec fn call_type(name: Text, types: Seq<Checked>) -> Checked {
    if name == "if"@ && types.len() == 3 {
        either(types[1], types[2])
    } else if name == "case"@ {
        one_of(types, 1, 2)
    } else if name == "coalesce"@ || name == "ifnull"@ || name == "min"@ || name == "max"@ {
        one_of(types, 0, 1)
    } else if name == "nullif"@ && types.len() == 2 {
        // Splunk runs `nullif(n=5,n=5)` where a condition's cannot be set.
        if types[0] is Bool {
            Checked::Any
        } else {
            types[0]
        }
    } else if name == "split"@ || name == "mvzip"@ {
        Checked::Several
    } else if name == "null"@ {
        Checked::Null
    } else if is_condition(name) {
        Checked::Bool
    } else if gives_text(name) {
        Checked::Str
    } else if gives_number(name) {
        Checked::Num
    } else {
        Checked::Any
    }
}

/// The functions of one argument.
pub open spec fn takes_one(name: Text) -> bool {
    ||| name == "abs"@
    ||| name == "ceil"@
    ||| name == "floor"@
    ||| name == "exact"@
    ||| name == "exp"@
    ||| name == "ln"@
    ||| name == "sqrt"@
    ||| name == "sigfig"@
    ||| name == "len"@
    ||| name == "lower"@
    ||| name == "upper"@
    ||| name == "urldecode"@
    ||| name == "mvcount"@
    ||| name == "mvdedup"@
    ||| name == "mvsort"@
    ||| name == "mvfilter"@
    ||| name == "isnull"@
    ||| name == "isnotnull"@
    ||| name == "isnum"@
    ||| name == "isint"@
    ||| name == "isstr"@
    ||| name == "isbool"@
    ||| name == "isdouble"@
    ||| name == "ismv"@
    ||| name == "md5"@
    ||| name == "sha1"@
    ||| name == "sha256"@
    ||| name == "sha512"@
}

/// The functions of two arguments.
pub open spec fn takes_two(name: Text) -> bool {
    ||| name == "pow"@
    ||| name == "split"@
    ||| name == "mvjoin"@
    ||| name == "mvfind"@
    ||| name == "mvmap"@
    ||| name == "like"@
    ||| name == "match"@
    ||| name == "cidrmatch"@
    ||| name == "strftime"@
    ||| name == "strptime"@
    ||| name == "relative_time"@
    ||| name == "nullif"@
}

/// Whether Splunk takes this many arguments of a function (10.6.1 was asked from none
/// to six). Another number is "The arguments to the '…' function are invalid".
pub open spec fn takes(name: Text, n: nat) -> bool {
    &&& takes_one(name) ==> n == 1
    &&& takes_two(name) ==> n == 2
    &&& (name == "if"@ || name == "replace"@) ==> n == 3
    &&& (name == "now"@ || name == "time"@ || name == "pi"@ || name == "random"@ || name == "null"@
        || name == "true"@ || name == "false"@) ==> n == 0
    &&& (name == "log"@ || name == "round"@ || name == "trim"@ || name == "ltrim"@ || name
        == "rtrim"@ || name == "tonumber"@ || name == "tostring"@) ==> 1 <= n <= 2
    &&& (name == "substr"@ || name == "mvindex"@ || name == "mvzip"@) ==> 2 <= n <= 3
    &&& (name == "mvappend"@ || name == "coalesce"@ || name == "ifnull"@) ==> n >= 2
    &&& (name == "min"@ || name == "max"@) ==> n >= 1
    &&& (name == "case"@ || name == "validate"@) ==> n >= 2 && n % 2 == 0
}

/// What Splunk refuses by what is written: `mvindex(l,1,0)`, whose ends are on one side
/// and the wrong way round; `log(n,0)`; `tonumber("0x1F")`, a written text that is no
/// number; and `mvzip(n,"a")`.
pub(in crate::spl) open spec fn written_refused(name: Text, parts: Seq<plain::Expr>) -> bool {
    ||| name == "mvindex"@ && parts.len() == 3 && match (
        written_whole(parts[1]),
        written_whole(parts[2]),
    ) {
        (Some(a), Some(b)) => (a < 0) == (b < 0) && a > b,
        _ => false,
    }
    ||| name == "log"@ && parts.len() == 2 && match written_whole(parts[1]) {
        Some(base) => base <= 0,
        None => false,
    }
    ||| name == "tonumber"@ && parts.len() == 1 && match parts[0].says {
        plain::Says::Text(text) => read_number(text@) is None,
        _ => false,
    }
    ||| name == "mvzip"@ && parts.len() >= 2 && (parts[0].says is Text
        || parts[1].says is Text)
    // What separates is no sum: `split(s,(n+1))`.
    ||| (name == "split"@ || name == "mvjoin"@) && parts.len() == 2 && parts[1].says is Chain
}

/// Whether an argument of a type is refused at a place of a function.
pub open spec fn argument_refused(name: Text, at: int, n: nat, t: Checked) -> bool {
    ||| name == "if"@ && at == 0 && no_condition(t)
    ||| (name == "case"@ || name == "validate"@) && at % 2 == 0 && no_condition(t)
    ||| name == "mvfilter"@ && no_condition(t)
    ||| name == "mvmap"@ && at == 1 && t is Bool
    ||| takes_text(name) && at == 0 && no_text(t)
    ||| takes_texts(name) && no_text(t)
    ||| name == "mvzip"@ && at < 2 && no_text(t)
    ||| (name == "split"@ || name == "mvjoin"@) && at == 1 && no_text(t)
    ||| takes_numbers(name) && no_number(t)
    ||| (name == "substr"@ || name == "mvindex"@) && at > 0 && no_number(
        t,
    )
    // Splunk takes `trim(5)`.
    ||| (name == "trim"@ || name == "ltrim"@ || name == "rtrim"@ || name == "tonumber"@) && (
    t is Bool || t is Null)
    ||| name == "strftime"@ && at == 0 && t is Bool
    ||| name == "strftime"@ && at == 1 && no_text(
        t,
    )
    // "The arguments to the 'max' function are invalid" for a condition, as `coalesce`.
    ||| (name == "min"@ || name == "max"@ || name == "coalesce"@ || name == "ifnull"@) && t is Bool
}

// ---- The check
/// The type of a part, and whether it or something in it is refused.
pub(in crate::spl) open spec fn checked(of: plain::Expr) -> (Checked, bool)
    decreases of,
{
    match of.says {
        plain::Says::All(parts) => (
            Checked::Bool,
            exists|i: int|
                0 <= i < parts@.len() && (checked(#[trigger] parts@[i]).1 || no_operand(
                    checked(parts@[i]).0,
                )),
        ),
        plain::Says::Any(parts) => (
            Checked::Bool,
            exists|i: int|
                0 <= i < parts@.len() && (checked(#[trigger] parts@[i]).1 || no_operand(
                    checked(parts@[i]).0,
                )),
        ),
        plain::Says::Xor(a, b) => {
            let (x, y) = (checked(*a), checked(*b));
            (Checked::Bool, x.1 || y.1 || no_operand(x.0) || no_operand(y.0))
        },
        // Splunk refuses `NOT NOT n=5`, and runs `NOT (NOT n=5)`.
        plain::Says::Not(a) => {
            let x = checked(*a);
            let twice = a.says is Not && a.at.span == a.outer.span;
            (Checked::Bool, x.1 || no_operand(x.0) || twice)
        },
        // "The '==' operator received different types."
        plain::Says::Compare(sign, _, a, b) => {
            let (x, y) = (checked(*a), checked(*b));
            let (s, t) = (x.0, y.0);
            let differ = s is Null || t is Null || ((s is Str || s is Several) && t is Num) || (
            s is Num && (t is Str || t is Several)) || (s is Bool && !(t is Bool || t is Any)) || (
            t is Bool && !(s is Bool || s is Any));
            let ordered = !(sign is Eq || sign is Ne);
            let unordered = s is Bool || t is Bool || s is Several || t is Several;
            (Checked::Bool, x.1 || y.1 || differ || (ordered && unordered))
        },
        // Splunk runs `"5" IN (5)` and `true() IN (1)`: no types are compared here.
        plain::Says::Among(x, items) => (
            Checked::Bool,
            checked(*x).1 || exists|i: int|
                0 <= i < items@.len() && checked(#[trigger] items@[i]).1,
        ),
        plain::Says::AmongMacro(x, _) => (Checked::Bool, checked(*x).1),
        plain::Says::Like(a, b) => {
            let (x, y) = (checked(*a), checked(*b));
            (Checked::Bool, x.1 || y.1 || no_text(x.0) || no_text(y.0))
        },
        plain::Says::Chain(first, rest) => chained(
            checked(*first),
            Seq::new(
                rest@.len(),
                |i: int|
                    if 0 <= i < rest@.len() {
                        (rest@[i].0, checked(rest@[i].1))
                    } else {
                        (plain::Join::Point, (Checked::Any, false))
                    },
            ),
            |join: plain::Join, a: (Checked, bool), b: (Checked, bool)| join_type(join, a, b),
        ),
        plain::Says::Minus(a) => {
            let x = checked(*a);
            (Checked::Num, x.1 || no_number(x.0))
        },
        // Splunk: `+lower(n)+1` is refused as `lower(n)+1` is.
        plain::Says::Plus(a) => checked(*a),
        plain::Says::Call(name, parts) => {
            let n = parts@.len();
            let types = Seq::new(
                n,
                |i: int|
                    if 0 <= i < parts@.len() {
                        checked(parts@[i]).0
                    } else {
                        Checked::Any
                    },
            );
            let inner = exists|i: int|
                0 <= i < parts@.len() && (checked(#[trigger] parts@[i]).1 || argument_refused(
                    name@,
                    i,
                    n,
                    checked(parts@[i]).0,
                ));
            // Splunk refuses `mvfilter(true())`, `mvfilter(l=n)`, and `mvmap` over
            // `5`, `n+1`, `len(s)` or `mvappend(n,s)`. It runs `mvmap(lower(s),…)`,
            // which is a box.
            let over_a_text = n == 2 && (checked(parts@[0]).0 is Str || checked(
                parts@[0],
            ).0 is Several) && match parts@[0].says {
                plain::Says::Call(called, _) => !(called@ == "mvappend"@),
                _ => false,
            };
            let lists = (name@ == "mvfilter"@ && n == 1 && one_field(parts@[0]) is None) || (name@
                == "mvmap"@ && n == 2 && named(parts@[0]) is None && !over_a_text);
            // A `split` of two written texts is worked out before the type check, so
            // `split("5",",")+n` runs, and `split("5,a",",")+n` does not.
            let folded = name@ == "split"@ && n == 2 && match (parts@[0].says, parts@[1].says) {
                (plain::Says::Text(text), plain::Says::Text(by)) => split(text@, by@).len() == 1,
                _ => false,
            };
            (
                if folded {
                    Checked::Str
                } else {
                    call_type(name@, types)
                },
                inner || lists || !takes(name@, n) || written_refused(name@, parts@),
            )
        },
        plain::Says::Name(name) => (
            if name@.contains('.') {
                Checked::Str
            } else {
                Checked::Field
            },
            false,
        ),
        plain::Says::Field(_) => (Checked::Field, false),
        plain::Says::Number(_) => (Checked::Num, false),
        plain::Says::Text(_) => (Checked::Str, false),
        plain::Says::Macro(_) => (Checked::Any, false),
        plain::Says::Unread(..) => (Checked::Any, false),
    }
}

/// Whether Splunk's type check does not take an expression, so that nothing is said of
/// it. What takes the value has to ask one thing more: `eval` sets no condition's
/// ("Fields cannot be assigned a boolean result"), and `where` takes nothing else.
///
/// Splunk works out what is written before its check, and this does not: it refuses
/// `if(1=0,n,"5")+1`, a text, which has a meaning here.
pub(in crate::spl) open spec fn refused(cols: Layout, of: plain::Expr) -> bool {
    checked(of).1
}

// ---- What is known before there is a row
/// What an expression gives is said to be of a kind, with one value or several.
pub open spec fn column(kind: Kind, list: bool) -> Column {
    Column { kind, list, evaluated: true }
}

/// Nothing is known: a text, a number or several values.
pub open spec fn anything() -> Column {
    column(Kind::Text, true)
}

/// What is known of one of two: the kind they share, and several where either may.
pub open spec fn either_column(a: Column, b: Column) -> Column {
    column(
        if a.kind == b.kind {
            a.kind
        } else {
            Kind::Text
        },
        a.list || b.list,
    )
}

/// What is known of one of the parts at `from`, `from + step`, and so on; a `null()`
/// counts for none. None where there is no other.
pub open spec fn one_column(
    columns: Seq<Column>,
    types: Seq<Checked>,
    from: int,
    step: int,
) -> Option<Column>
    decreases
            if from < columns.len() {
                columns.len() - from
            } else {
                0
            },
{
    if 0 <= from < columns.len() && from < types.len() && step > 0 {
        let rest = one_column(columns, types, from + step, step);
        if types[from] is Null {
            rest
        } else {
            match rest {
                Some(other) => Some(either_column(columns[from], other)),
                None => Some(columns[from]),
            }
        }
    } else {
        None
    }
}

/// [`one_column`], with a text where every part is `null()`.
pub open spec fn picked(columns: Seq<Column>, types: Seq<Checked>, from: int, step: int) -> Column {
    match one_column(columns, types, from, step) {
        Some(of) => of,
        None => column(Kind::Text, false),
    }
}

/// Whether a part of this type may be a text that is written or made when it runs,
/// which `+` puts together with the other side: `mvindex(m,0)` of several values,
/// what `if` or `coalesce` picks.
pub open spec fn may_be_text(t: Checked) -> bool {
    t is Str || t is Several || t is Any
}

/// What is known of two columns with a join between them, by what is known of each and
/// its type. A time plus or minus a number is a time; two times give a number. `+` of
/// a part that may be a text is a text or nothing (Splunk: `s+mvindex(m,0)` is aBc1,
/// `_time+"a"` is 1767225600a).
pub(in crate::spl) open spec fn join_column(
    join: plain::Join,
    a: Column,
    b: Column,
    s: Checked,
    t: Checked,
) -> Column {
    let (x, y) = (a.kind, b.kind);
    if join is Point {
        column(Kind::Str, false)
    } else if binds(join) {
        column(Kind::Num, false)
    } else if join is Minus {
        column(
            if x is Time && !(y is Time) {
                Kind::Time
            } else {
                Kind::Num
            },
            false,
        )
    } else if may_be_text(s) || may_be_text(t) {
        column(Kind::Text, false)
    } else if (x is Time && y is Time) || (x is Num && y is Num) {
        column(Kind::Num, false)
    } else if (x is Time && y is Num) || (x is Num && y is Time) {
        column(Kind::Time, false)
    } else {
        column(Kind::Text, false)
    }
}

/// What is known of two parts with a join between them, with their types.
pub(in crate::spl) open spec fn join_known(
    join: plain::Join,
    a: (Column, Checked),
    b: (Column, Checked),
) -> (Column, Checked) {
    (join_column(join, a.0, b.0, a.1, b.1), join_type(join, (a.1, false), (b.1, false)).0)
}

/// The kind of a value that is a text, or a number where `sure` is false.
pub open spec fn text_if(sure: bool) -> Kind {
    if sure {
        Kind::Str
    } else {
        Kind::Text
    }
}

/// Whether the places of a part of a list are written.
pub(in crate::spl) open spec fn written_places(parts: Seq<plain::Expr>) -> bool {
    &&& parts.len() == 2 || parts.len() == 3
    &&& written_whole(parts[1]) is Some
    &&& parts.len() == 3 ==> written_whole(parts[2]) is Some
}

/// What is known of a call of a function on values, by its name, what is known of its
/// arguments and what is written. Where the call may be a box, nothing is known.
pub(in crate::spl) open spec fn function_column(
    name: Text,
    columns: Seq<Column>,
    types: Seq<Checked>,
    written: Seq<plain::Expr>,
) -> Column {
    let n = written.len();
    let first = if columns.len() > 0 {
        columns[0]
    } else {
        anything()
    };
    if is_condition(name) {
        column(Kind::Text, false)
    } else if ((name == "abs"@ || name == "ceil"@ || name == "ceiling"@ || name == "floor"@ || name
        == "ln"@ || name == "sqrt"@ || name == "sin"@ || name == "cos"@ || name == "tan"@ || name
        == "asin"@ || name == "acos"@ || name == "atan"@ || name == "len"@ || name == "length"@
        || name == "mvcount"@ || name == "tonumber"@) && n == 1) || ((name == "atan2"@ || name
        == "bit_and"@ || name == "bit_or"@ || name == "bit_xor"@) && n == 2) || (name == "pi"@ && n
        == 0) || (name == "round"@ && (n == 1 || (n == 2 && written_whole(written[1]) is Some)))
        || (name == "log"@ && (n == 1 || (n == 2 && (written_whole(written[1]) matches Some(base)
        && base > 1)))) || (name == "mvfind"@ && n == 2 && written_text(written[1]) is Some) {
        column(Kind::Num, false)
    } else if (name == "now"@ && n == 0) || (name == "relative_time"@ && n == 2 && written_text(
        written[1],
    ) is Some) {
        column(Kind::Time, false)
    } else if ((name == "md5"@ || name == "sha1"@ || name == "sha256"@ || name == "sha512"@ || name
        == "tostring"@ || name == "urldecode"@) && n == 1) || (name == "substr"@ && written_places(
        written,
    )) {
        column(Kind::Str, false)
    } else if name == "strftime"@ && n == 2 && written_text(written[1]) is Some {
        // Of each value of a list.
        column(Kind::Str, first.list)
    } else if name == "replace"@ && n == 3 && written_text(written[1]) is Some && written_text(
        written[2],
    ) is Some {
        // Where nothing is matched the value is as it was.
        column(text_if(first.kind is Str), false)
    } else if name == "mvjoin"@ && n == 2 {
        // One value is as it was; several are one text.
        column(
            if first.list {
                text_if(first.kind is Str)
            } else {
                first.kind
            },
            false,
        )
    } else if (name == "lower"@ || name == "upper"@) && n == 1 {
        column(Kind::Str, first.list)
    } else if (name == "trim"@ || name == "ltrim"@ || name == "rtrim"@) && (n == 1 || (n == 2
        && written_text(written[1]) is Some)) {
        column(Kind::Str, first.list)
    } else if name == "split"@ && n == 2 && (written_text(written[1]) matches Some(by) && by.len()
        > 0) {
        column(Kind::Str, true)
    } else if name == "mvzip"@ && (n == 2 || (n == 3 && written_text(written[2]) matches Some(
        by,
    ))) {
        column(Kind::Str, true)
    } else if (name == "mvdedup"@ || name == "mvsort"@) && n == 1 {
        column(first.kind, first.list)
    } else if name == "mvindex"@ && written_places(written) {
        column(first.kind, n == 3 && first.list)
    } else if (name == "min"@ || name == "max"@) && n >= 1 {
        // What they pick is a number where it is a time: Splunk: `typeof(min(_time))`
        // is `Number`, `min(_time)` is 1767225600, `min(_time,5)` 5 and `max(_time,"a")` a.
        let kind = picked(columns, types, 0, 1).kind;
        column(
            if kind is Time {
                Kind::Num
            } else {
                kind
            },
            false,
        )
    } else {
        anything()
    }
}

/// What is known of the value of an expression from the search alone. A column that is
/// not known to be of times holds no time: a time in it is its seconds
/// ([`plain`](super::super::plain)).
pub(in crate::spl) open spec fn known(cols: Layout, of: plain::Expr) -> Column
    decreases of,
{
    match of.says {
        plain::Says::All(_) | plain::Says::Any(_) | plain::Says::Xor(..) | plain::Says::Not(_) => {
            column(Kind::Text, false)
        },
        plain::Says::Compare(..)
        | plain::Says::Among(..)
        | plain::Says::AmongMacro(..)
        | plain::Says::Like(..) => column(Kind::Text, false),
        plain::Says::Chain(first, rest) => chained(
            (known(cols, *first), checked(*first).0),
            Seq::new(
                rest@.len(),
                |i: int|
                    if 0 <= i < rest@.len() {
                        (rest@[i].0, (known(cols, rest@[i].1), checked(rest@[i].1).0))
                    } else {
                        (plain::Join::Point, (anything(), Checked::Any))
                    },
            ),
            |join: plain::Join, a: (Column, Checked), b: (Column, Checked)| join_known(join, a, b),
        ).0,
        plain::Says::Minus(_) => column(Kind::Num, false),
        plain::Says::Plus(a) => known(cols, *a),
        plain::Says::Call(name, parts) => {
            let n = parts@.len();
            if name@ == "mvfilter"@ && n == 1 && one_field(parts@[0]) is Some {
                let list = known_of(cols, one_field(parts@[0])->0);
                column(list.kind, list.list)
            } else if name@ == "mvmap"@ && n == 2 && named(parts@[0]) is Some {
                let list = named(parts@[0])->0;
                // What is looked into stands for one value of a field.
                let inner = Layout {
                    elements: Map::<Text, Text>::empty().insert(list, "it"@),
                    ..cols
                };
                let of = known(inner, parts@[1]);
                // The values are those of a list, where a time is its seconds.
                column(
                    if of.kind is Time {
                        Kind::Num
                    } else {
                        of.kind
                    },
                    known_of(cols, list).list || of.list,
                )
            } else {
                let columns = Seq::new(
                    n,
                    |i: int|
                        if 0 <= i < parts@.len() {
                            known(cols, parts@[i])
                        } else {
                            anything()
                        },
                );
                let types = Seq::new(
                    n,
                    |i: int|
                        if 0 <= i < parts@.len() {
                            checked(parts@[i]).0
                        } else {
                            Checked::Any
                        },
                );
                if name@ == "if"@ && n == 3 {
                    either_column(
                        if types[1] is Null {
                            columns[2]
                        } else {
                            columns[1]
                        },
                        if types[2] is Null {
                            columns[1]
                        } else {
                            columns[2]
                        },
                    )
                } else if (name@ == "case"@ || name@ == "validate"@) && n >= 2 && n % 2 == 0 {
                    picked(columns, types, 1, 2)
                } else if (name@ == "coalesce"@ || name@ == "ifnull"@) && n >= 1 {
                    picked(columns, types, 0, 1)
                } else if name@ == "nullif"@ && n == 2 {
                    columns[0]
                } else if name@ == "null"@ {
                    column(Kind::Text, false)
                } else {
                    function_column(name@, columns, types, parts@)
                }
            }
        },
        plain::Says::Name(name) => if name@.contains('.') {
            column(Kind::Str, false)
        } else {
            let of = known_of(cols, name@);
            column(of.kind, of.list)
        },
        plain::Says::Field(name) => {
            let of = known_of(cols, name@);
            column(of.kind, of.list)
        },
        plain::Says::Number(_) => column(Kind::Num, false),
        plain::Says::Text(_) => column(Kind::Str, false),
        plain::Says::Macro(_) => anything(),
        plain::Says::Unread(..) => anything(),
    }
}

} // verus!
