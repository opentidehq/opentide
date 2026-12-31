//! The functions of a call that take only fields and written texts and give one value by one
//! expression: `length()`, `urlDecode()`, `base64Decode()`, `parseHexString()`, `now()`,
//! `start()`, `end()`, the parts of a time, `round()`, the `math:` functions, `array:length()`,
//! `concatArray()`, `beta:param()` and `parseInt()`.
//!
//! What each gives is proved where it is made (`edits`, `times`, `numbers`, `arrays`, `param`). Here a call is
//! told apart by its name, its arguments are asked for, and it is the vendor's where the
//! meaning says nothing.
use opentide_cql::reading::Call;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{Arg, each_once, misfits};
use opentide_mir::{Value as Read, read_number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::date_part;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::civil;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::split;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

use crate::form::Term;
use crate::placed;
#[cfg(verus_keep_ghost)]
use crate::told::worth;
use crate::words::DatePart;

#[cfg(verus_keep_ghost)]
use super::super::DEPTH;
use super::super::expr::Ty;
#[cfg(verus_keep_ghost)]
use super::super::expr::{has_value, vendors_worth};
use super::super::given::{Named, named};
#[cfg(verus_keep_ghost)]
use super::super::meaning::format::{format_given, formatted};
#[cfg(verus_keep_ghost)]
use super::super::meaning::numbers::double;
#[cfg(verus_keep_ghost)]
use super::super::meaning::numbers::{
    duration_given, is_math, math_given, math_of, parse_int_given, round_given, round_of,
    subnet_given,
};
#[cfg(verus_keep_ghost)]
use super::super::meaning::texts::{
    base64_given, cluster_length, groups_that_match, hex_given, length_given, plain_replacement,
    replace_flags, replace_given, replace_of, substring_given, substring_of, text_length_given,
    trim_given, trimmed, url_given, written_of, written_or,
};
#[cfg(verus_keep_ghost)]
use super::super::meaning::times::{
    TimePart, format_time_given, part_of, time_given, time_part_of,
};
#[cfg(verus_keep_ghost)]
use super::super::meaning::values::{
    array_length_given, call_value, concat_array_given, field_value, given as said_of,
    has_parameter, listed_fields, named_as, named_value, param_given, split_string_given, takes,
    window_value, written_int,
};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, args_of, argument, expr_arg, literal_of, millis, other, room};
use super::super::numbers::formats::Formatted;
use super::super::numbers::lasting::lasting;
use super::super::numbers::two::{Pair, pair};
#[cfg(verus_keep_ghost)]
use super::super::numbers::two::{first_of, lemma_one_of_pair, pair_of, second_of};
#[cfg(verus_keep_ghost)]
use super::super::seen::{one_string, vendors};
use super::super::steps::given;
use super::super::times::Shown;
#[cfg(verus_keep_ghost)]
use super::super::times::shown::shown_part;
use super::super::{Columns, Lowerer};
#[cfg(verus_keep_ghost)]
use super::is_the_vendors;
use super::{as_is_a_name, gives_a_parameter_twice};

verus! {

/// A function of this module.
#[derive(Clone, Copy)]
pub(super) enum Leaf {
    /// `length()`.
    Length,
    /// `urlDecode()`.
    Url,
    /// `base64Decode()`.
    Base64,
    /// `parseHexString()`.
    Hex,
    /// `now()`.
    Now,
    /// `start()`.
    Start,
    /// `end()`.
    End,
    /// `time:year()` and the functions like it.
    Time(Shown),
    /// `round()`.
    Round,
    /// A `math:` function of one number.
    Math,
    /// `text:length()`.
    Characters,
    /// `text:substring()`.
    Substring,
    /// `text:trim()`.
    Trim,
    /// `splitString()`, of which only the part at an `index` is a value.
    Part,
    /// `replace()`.
    Replace,
    /// A `math:` function of two numbers.
    Pair(Pair),
    /// `duration()`.
    Lasting,
    /// `subnet()`.
    Subnet,
    /// `array:length()`.
    Count,
    /// `concatArray()`.
    Joined,
    /// `beta:param()`.
    Parameter,
    /// `parseInt()`.
    Integer,
    /// `format()`.
    Format,
    /// `formatTime()`.
    Stamp,
}

/// What a parameter writes where a whole number is asked for.
pub(in crate::cql) enum Written {
    /// It is left out.
    LeftOut,
    /// A whole number.
    Number(i64),
    /// What is computed, or is no whole number.
    Other,
}

/// The `math:` functions of one number.
spec fn is_math_of_one(name: Text) -> bool {
    is_math(name) && name != "math:mod"@ && name != "math:pow"@ && name != "math:arctan2"@
}

/// Which part of a time a function gives.
spec fn shown_of(name: Text) -> Option<Shown> {
    if name == "time:year"@ {
        Some(Shown::Date(DatePart::Year))
    } else if name == "time:month"@ {
        Some(Shown::Date(DatePart::Month))
    } else if name == "time:dayOfMonth"@ {
        Some(Shown::Date(DatePart::Day))
    } else if name == "time:hour"@ {
        Some(Shown::Date(DatePart::Hour))
    } else if name == "time:minute"@ {
        Some(Shown::Date(DatePart::Minute))
    } else if name == "time:second"@ {
        Some(Shown::Date(DatePart::Second))
    } else if name == "time:dayOfWeek"@ {
        Some(Shown::Date(DatePart::Weekday))
    } else if name == "time:dayOfYear"@ {
        Some(Shown::Date(DatePart::Yearday))
    } else if name == "time:dayOfWeekName"@ {
        Some(Shown::DayName)
    } else if name == "time:monthName"@ {
        Some(Shown::MonthName)
    } else if name == "time:millisecond"@ {
        Some(Shown::Millisecond)
    } else if name == "time:weekOfYear"@ {
        Some(Shown::Week)
    } else {
        None
    }
}

/// The function of this module that a name is.
pub(super) closed spec fn leaf_of(name: Text) -> Option<Leaf> {
    if name == "length"@ {
        Some(Leaf::Length)
    } else if name == "urlDecode"@ {
        Some(Leaf::Url)
    } else if name == "base64Decode"@ {
        Some(Leaf::Base64)
    } else if name == "parseHexString"@ {
        Some(Leaf::Hex)
    } else if name == "now"@ {
        Some(Leaf::Now)
    } else if name == "start"@ {
        Some(Leaf::Start)
    } else if name == "end"@ {
        Some(Leaf::End)
    } else if name == "round"@ {
        Some(Leaf::Round)
    } else if shown_of(name) is Some {
        Some(Leaf::Time(shown_of(name)->0))
    } else if is_math_of_one(name) {
        Some(Leaf::Math)
    } else if name == "text:length"@ {
        Some(Leaf::Characters)
    } else if name == "text:substring"@ {
        Some(Leaf::Substring)
    } else if name == "text:trim"@ {
        Some(Leaf::Trim)
    } else if name == "splitString"@ {
        Some(Leaf::Part)
    } else if name == "replace"@ {
        Some(Leaf::Replace)
    } else if name == "duration"@ {
        Some(Leaf::Lasting)
    } else if name == "subnet"@ {
        Some(Leaf::Subnet)
    } else if name == "array:length"@ {
        Some(Leaf::Count)
    } else if name == "concatArray"@ {
        Some(Leaf::Joined)
    } else if name == "beta:param"@ {
        Some(Leaf::Parameter)
    } else if name == "parseInt"@ {
        Some(Leaf::Integer)
    } else if name == "format"@ {
        Some(Leaf::Format)
    } else if name == "formatTime"@ {
        Some(Leaf::Stamp)
    } else if pair_of(name) is Some {
        Some(Leaf::Pair(pair_of(name)->0))
    } else {
        None
    }
}

/// What the meaning says of a function of this module.
spec fn leaf_given(q: Asked, leaf: Leaf, name: Text, args: Seq<(Text, Arg)>, depth: nat) -> Option<
    Value,
> {
    match leaf {
        Leaf::Length => length_given(q, args),
        Leaf::Url => url_given(q, args),
        Leaf::Base64 => base64_given(q, args),
        Leaf::Hex => hex_given(q, args),
        Leaf::Now => Some(millis(Value::Time(q.now))),
        Leaf::Start => Some(window_value(q.start)),
        Leaf::End => Some(window_value(q.end)),
        Leaf::Time(part) => time_given(q, shown_part(part), args),
        Leaf::Round => round_given(q, args),
        Leaf::Math | Leaf::Pair(_) => math_given(q, name, args),
        Leaf::Characters => text_length_given(q, args, depth),
        Leaf::Substring => substring_given(q, args, depth),
        Leaf::Trim => trim_given(q, args, depth),
        Leaf::Part => split_string_given(q, args),
        Leaf::Replace => replace_given(q, args),
        Leaf::Lasting => duration_given(q, args),
        Leaf::Subnet => subnet_given(q, args),
        Leaf::Count => array_length_given(q, args),
        Leaf::Joined => concat_array_given(q, args),
        Leaf::Parameter => param_given(q, args),
        Leaf::Integer => parse_int_given(q, args),
        Leaf::Format => format_given(q, args),
        Leaf::Stamp => format_time_given(q, args),
    }
}

/// Whether a function reads more than the fields it is given: the elements of an array,
/// or what the run has for a parameter.
spec fn reads_more(leaf: Leaf) -> bool {
    leaf is Count || leaf is Joined || leaf is Parameter
}

/// Whether a function reads the characters of a text, which is an expression.
spec fn of_a_text(leaf: Leaf) -> bool {
    leaf is Characters || leaf is Substring || leaf is Trim
}

/// The place that a parameter writes: `None` for what is no whole number.
spec fn place_in(args: Seq<(Text, Arg)>, name: Text) -> Option<Option<int>> {
    if argument(args, name) is Some {
        match written_int(written_of(args, name)) {
            Some(n) => Some(Some(n)),
            None => None,
        }
    } else {
        Some(None)
    }
}

/// What such a function gives for the value of its text.
spec fn text_gives(leaf: Leaf, args: Seq<(Text, Arg)>, v: Value) -> Option<Value> {
    match leaf {
        Leaf::Characters => cluster_length(v),
        Leaf::Substring => match (place_in(args, "begin"@), place_in(args, "end"@)) {
            (Some(b), Some(e)) => substring_of(
                v,
                match b {
                    Some(n) => n,
                    None => 0,
                },
                e,
            ),
            _ => None,
        },
        _ => match written_or(args, "mode"@, "both"@) {
            Some(mode) => trimmed(mode, v),
            None => None,
        },
    }
}

/// The parameter of the text.
spec fn text_parameter(leaf: Leaf) -> Text {
    if leaf is Trim {
        "field"@
    } else {
        "string"@
    }
}

/// The meaning of such a function is what it gives for the value of its argument.
proof fn lemma_text_gives(q: Asked, leaf: Leaf, name: Text, args: Seq<(Text, Arg)>, depth: nat)
    requires
        of_a_text(leaf),
        depth < DEPTH,
    ensures
        leaf_given(q, leaf, name, args, depth) == (match argument(args, text_parameter(leaf)) {
            Some(arg) => text_gives(leaf, args, expr_arg(q, arg, depth + 1)),
            None => None,
        }),
{
    match leaf {
        Leaf::Characters => {
            assert(leaf_given(q, leaf, name, args, depth) == text_length_given(q, args, depth));
        },
        Leaf::Substring => {
            assert(leaf_given(q, leaf, name, args, depth) == substring_given(q, args, depth));
        },
        _ => {
            assert(leaf_given(q, leaf, name, args, depth) == trim_given(q, args, depth));
        },
    }
}

/// The parameters of a function of this module, without `as`.
spec fn leaf_parameter(leaf: Leaf, of: Text) -> bool {
    match leaf {
        Leaf::Length | Leaf::Url | Leaf::Math => of == "field"@,
        Leaf::Base64 | Leaf::Hex => of == "field"@ || of == "charset"@,
        Leaf::Now | Leaf::Start | Leaf::End => false,
        Leaf::Time(_) => of == "field"@ || of == "timezone"@ || of == "timezoneField"@,
        Leaf::Round => of == "field"@ || of == "how"@,
        Leaf::Characters => of == "string"@,
        Leaf::Substring => of == "string"@ || of == "begin"@ || of == "end"@,
        Leaf::Trim => of == "field"@ || of == "mode"@,
        Leaf::Part => of == "field"@ || of == "by"@ || of == "index"@,
        Leaf::Replace => of == "field"@ || of == "regex"@ || of == "replacement"@ || of == "with"@
            || of == "flags"@,
        Leaf::Lasting => of == "duration"@,
        Leaf::Subnet => of == "field"@ || of == "bits"@,
        Leaf::Count => of == "array"@,
        Leaf::Joined => of == "field"@ || of == "from"@ || of == "to"@ || of == "prefix"@ || of
            == "separator"@ || of == "suffix"@,
        Leaf::Parameter => of == "parameter"@,
        Leaf::Integer => of == "field"@ || of == "radix"@ || of == "endian"@,
        Leaf::Format => of == "format"@ || of == "field"@ || of == "timezone"@,
        Leaf::Stamp => of == "format"@ || of == "field"@ || of == "locale"@ || of == "timezone"@
            || of == "unit"@,
        Leaf::Pair(pair) => of == first_of(pair) || of == second_of(pair),
    }
}

/// Whether a function has a parameter, `as` among them.
#[verifier::opaque]
pub(super) open spec fn has(name: Text, of: Text) -> bool {
    of == "as"@ || has_parameter(name, of)
}

/// Whether the meaning says of a function what is said here.
spec fn is_said(name: Text) -> bool {
    &&& forall|of: Text| #[trigger]
        has(name, of) == (of == "as"@ || leaf_parameter(leaf_of(name)->0, of))
    &&& forall|q: Asked, args: Seq<(Text, Arg)>, depth: nat| #[trigger]
        said_of(q, name, args, depth) == leaf_given(q, leaf_of(name)->0, name, args, depth)
}

/// The functions with a name of their own.
proof fn lemma_plain(name: Text)
    requires
        leaf_of(name) is Some,
        !(leaf_of(name)->0 is Time),
        !(leaf_of(name)->0 is Math),
        !(leaf_of(name)->0 is Pair),
        !of_a_text(leaf_of(name)->0),
    ensures
        is_said(name),
{
    reveal(has);
    letters!["length" "urlDecode" "base64Decode" "parseHexString" "now" "start" "end" "round"
        "if" "coalesce" "concat" "concatArray" "getField" "beta:param" "array:length"
        "splitString" "format" "formatTime" "parseTimestamp" "lower" "upper" "text:length"
        "replace" "crypto:md5" "crypto:sha1" "crypto:sha256" "text:substring" "text:trim"
        "parseInt" "shannonEntropy" "duration" "subnet" "geohash" "geography:distance"
        "bitfield:extractFlagsAsString" "bitfield:extractFlagsAsArray" "math:mod" "math:pow"
        "math:arctan2" "time:year" "time:month" "time:dayOfMonth" "time:hour" "time:minute"
        "time:second" "time:millisecond" "time:dayOfWeek" "time:dayOfYear" "time:weekOfYear"
        "time:dayOfWeekName" "time:monthName"];
    assert(time_part_of(name) is None) by {
        assert(name.len() < 5 || name[4] != ':' || name[0] != 't');
    }
}

/// The functions of the characters of a text.
proof fn lemma_text(name: Text)
    requires
        leaf_of(name) is Some,
        of_a_text(leaf_of(name)->0),
    ensures
        is_said(name),
{
    reveal(has);
    letters!["length" "urlDecode" "base64Decode" "parseHexString" "now" "start" "end" "round"
        "if" "coalesce" "concat" "concatArray" "getField" "beta:param" "array:length"
        "splitString" "format" "formatTime" "parseTimestamp" "lower" "upper" "text:length"
        "replace" "crypto:md5" "crypto:sha1" "crypto:sha256" "text:substring" "text:trim"];
    assert(name.len() >= 9 && name[0] == 't' && name[1] == 'e' && name[4] == ':');
    assert(time_part_of(name) is None);
}

/// The parts of a time.
proof fn lemma_part(name: Text)
    requires
        shown_of(name) is Some,
    ensures
        leaf_of(name) == Some(Leaf::Time(shown_of(name)->0)),
        is_said(name),
{
    reveal(has);
    letters!["text:length" "text:substring" "text:trim" "length" "urlDecode" "base64Decode" "parseHexString" "now" "start" "end" "round"
        "if" "coalesce" "concat" "concatArray" "getField" "beta:param" "array:length"
        "splitString" "format" "formatTime" "parseTimestamp" "time:year" "time:month"
        "time:dayOfMonth" "time:hour" "time:minute" "time:second" "time:millisecond"
        "time:dayOfWeek" "time:dayOfYear" "time:weekOfYear" "time:dayOfWeekName"
        "time:monthName"];
    assert(name.len() >= 9 && name[4] == ':');
    assert(time_part_of(name) == Some(shown_part(shown_of(name)->0)));
}

/// The `math:` functions of one number.
proof fn lemma_math(name: Text)
    requires
        is_math_of_one(name),
    ensures
        leaf_of(name) == Some(Leaf::Math),
        is_said(name),
{
    reveal(has);
    letters!["text:length" "text:substring" "text:trim" "length" "urlDecode" "base64Decode" "parseHexString" "now" "start" "end" "round"
        "if" "coalesce" "concat" "concatArray" "getField" "beta:param" "array:length"
        "splitString" "format" "formatTime" "parseTimestamp" "lower" "upper" "text:length"
        "replace" "crypto:md5" "crypto:sha1" "crypto:sha256" "text:substring" "text:trim"
        "parseInt" "shannonEntropy" "duration" "subnet" "geohash" "geography:distance"
        "bitfield:extractFlagsAsString" "bitfield:extractFlagsAsArray" "time:year" "time:month"
        "time:dayOfMonth" "time:hour" "time:minute" "time:second" "time:millisecond"
        "time:dayOfWeek" "time:dayOfYear" "time:weekOfYear" "time:dayOfWeekName"
        "time:monthName" "math:abs" "math:arccos" "math:arcsin" "math:arctan" "math:ceil"
        "math:cos" "math:exp" "math:floor" "math:log" "math:log10" "math:log2" "math:sin"
        "math:sqrt" "math:tan"];
    assert(name.len() >= 8 && name[0] == 'm' && name[4] == ':');
}

/// And of two.
proof fn lemma_pair(name: Text)
    requires
        pair_of(name) is Some,
    ensures
        leaf_of(name) == Some(Leaf::Pair(pair_of(name)->0)),
        is_said(name),
{
    reveal(has);
    letters!["text:length" "text:substring" "text:trim" "length" "urlDecode" "base64Decode" "parseHexString" "now" "start" "end" "round"
        "if" "coalesce" "concat" "concatArray" "getField" "beta:param" "array:length"
        "splitString" "format" "formatTime" "parseTimestamp" "lower" "upper"
        "replace" "crypto:md5" "crypto:sha1" "crypto:sha256"
        "parseInt" "shannonEntropy" "duration" "subnet" "geohash" "geography:distance"
        "bitfield:extractFlagsAsString" "bitfield:extractFlagsAsArray" "time:year" "time:month"
        "time:dayOfMonth" "time:hour" "time:minute" "time:second" "time:millisecond"
        "time:dayOfWeek" "time:dayOfYear" "time:weekOfYear" "time:dayOfWeekName"
        "time:monthName" "math:mod" "math:pow" "math:arctan2"];
    assert(name.len() >= 8 && name[0] == 'm' && name[4] == ':');
}

/// What is said here is what the meaning says.
proof fn lemma_leaf(name: Text)
    requires
        leaf_of(name) is Some,
    ensures
        is_said(name),
{
    match leaf_of(name)->0 {
        Leaf::Time(_) => lemma_part(name),
        Leaf::Math => lemma_math(name),
        Leaf::Pair(_) => lemma_pair(name),
        Leaf::Characters | Leaf::Substring | Leaf::Trim => lemma_text(name),
        _ => lemma_plain(name),
    }
}

/// The parameters of a function of this module.
proof fn lemma_parameters(name: Text)
    requires
        leaf_of(name) is Some,
    ensures
        forall|of: Text| #[trigger]
            has(name, of) == (of == "as"@ || leaf_parameter(leaf_of(name)->0, of)),
{
    lemma_leaf(name);
}

/// A call of parameters that the function has, each once, is one the meaning speaks of, and
/// a call of any other is not.
pub(super) proof fn lemma_only(call: Call, names: Seq<&str>)
    requires
        forall|of: Text| #[trigger]
            has(call.name@, of) <==> exists|k: int|
                0 <= k < names.len() && (#[trigger] names[k])@ == of,
    ensures
        each_once(call.args@, names) ==> takes(call.name@, args_of(call)),
        (exists|i: int| #[trigger] misfits(call.args@, names, i)) ==> !takes(
            call.name@,
            args_of(call),
        ),
{
    let args = args_of(call);
    let name = call.name@;
    if each_once(call.args@, names) {
        assert forall|i: int| 0 <= i < args.len() implies (#[trigger] args[i]).0 == "as"@
            || has_parameter(name, args[i].0) by {
            assert(args[i].0 == call.args@[i].0@);
            assert(has(name, args[i].0));
            reveal(has);
        }
        assert forall|i: int, j: int| 0 <= i < j < args.len() implies (#[trigger] args[i]).0 != (
        #[trigger] args[j]).0 by {
            assert(args[i].0 == call.args@[i].0@ && args[j].0 == call.args@[j].0@);
        }
    }
    if exists|i: int| #[trigger] misfits(call.args@, names, i) {
        let i = choose|i: int| #[trigger] misfits(call.args@, names, i);
        assert(args[i].0 == call.args@[i].0@);
        if takes(name, args) {
            reveal(has);
            assert(has(name, args[i].0));
            let j = choose|j: int| 0 <= j < i && (#[trigger] call.args@[j]).0@ == call.args@[i].0@;
            assert(args[j].0 == call.args@[j].0@);
        }
    }
}

/// What is said of a call of a function of this module, or else the vendor's answer.
spec fn leaf_or_vendors(leaf: Leaf, call: Call, depth: nat) -> super::OfRow {
    |q: Asked|
        match leaf_given(q, leaf, call.name@, args_of(call), depth) {
            Some(v) => v,
            None => vendors_worth(call, depth)(q),
        }
}

/// A number that a `math:` function gives is one value.
proof fn lemma_one_of_math(name: Text, v: Value)
    ensures
        one_string(math_of(name, v)),
{
    hide(cast);
}

/// So is a rounded one.
proof fn lemma_one_of_round(q: Asked, how: Text, v: Value)
    ensures
        round_of(q, how, v) matches Some(r) ==> one_string(r),
{
    hide(cast);
}

/// So is a part of a time.
proof fn lemma_one_of_part(part: TimePart, millis: int, zone: Text)
    ensures
        one_string(part_of(part, millis, zone)),
{
    hide(civil);
    hide(date_part);
}

/// The same of a number of a field.
#[verifier::spinoff_prover]
proof fn lemma_one_number(q: Asked, leaf: Leaf, name: Text, args: Seq<(Text, Arg)>, depth: nat)
    requires
        leaf is Math || leaf is Round,
    ensures
        leaf_given(q, leaf, name, args, depth) matches Some(v) ==> one_string(v),
{
    hide(cast);
    hide(math_of);
    hide(round_of);
    hide(part_of);
    hide(named_value);
    hide(text_length_given);
    hide(substring_given);
    hide(trim_given);
    if let Some(v) = named_value(q, args, "field"@) {
        lemma_one_of_math(name, v);
    }
    assert forall|how: Text, v: Value|
        (#[trigger] round_of(q, how, v)) matches Some(r) ==> one_string(r) by {
        lemma_one_of_round(q, how, v);
    }
}

/// The same of a time and of its parts.
#[verifier::spinoff_prover]
proof fn lemma_one_time(q: Asked, leaf: Leaf, name: Text, args: Seq<(Text, Arg)>, depth: nat)
    requires
        leaf is Time || leaf is Now || leaf is Start || leaf is End,
    ensures
        leaf_given(q, leaf, name, args, depth) matches Some(v) ==> one_string(v),
{
    hide(cast);
    hide(math_of);
    hide(round_of);
    hide(part_of);
    hide(named_value);
    hide(text_length_given);
    hide(substring_given);
    hide(trim_given);
    assert forall|part: TimePart, millis: int, zone: Text|
        one_string(#[trigger] part_of(part, millis, zone)) by {
        lemma_one_of_part(part, millis, zone);
    }
    if !(leaf is Time) {
        assert forall|t: int| one_string(#[trigger] millis(Value::Time(t))) by {
            reveal(cast);
        }
    }
}

/// What `replace()` gives of a value is no list and no map.
proof fn lemma_one_of_replace(q: Asked, pattern: Text, new: Text, flags: Text, v: Value)
    ensures
        replace_of(q, pattern, new, flags, v) matches Some(r) ==> one_string(r),
{
}

/// The same of a call of it.
proof fn lemma_one_replaced(q: Asked, args: Seq<(Text, Arg)>)
    ensures
        replace_given(q, args) matches Some(v) ==> one_string(v),
{
    hide(replace_of);
    hide(plain_replacement);
    hide(groups_that_match);
    hide(replace_flags);
    hide(written_of);
    hide(written_or);
    hide(field_value);
    assert forall|pattern: Text, new: Text, flags: Text, v: Value|
        (#[trigger] replace_of(q, pattern, new, flags, v)) matches Some(r) ==> one_string(r) by {
        lemma_one_of_replace(q, pattern, new, flags, v);
    }
}

/// A format is a text, or nothing.
proof fn lemma_one_formatted(q: Asked, args: Seq<(Text, Arg)>)
    ensures
        format_given(q, args) matches Some(v) ==> one_string(v),
{
    hide(formatted);
    hide(literal_of);
    hide(listed_fields);
}

/// What is said of a call is no list and no map.
#[verifier::spinoff_prover]
proof fn lemma_one_string_given(
    q: Asked,
    leaf: Leaf,
    name: Text,
    args: Seq<(Text, Arg)>,
    depth: nat,
)
    requires
        !of_a_text(leaf),
        !reads_more(leaf),
        !(leaf is Integer),
        leaf matches Leaf::Pair(pair) ==> pair_of(name) == Some(pair),
    ensures
        leaf_given(q, leaf, name, args, depth) matches Some(v) ==> one_string(v),
{
    hide(math_given);
    hide(round_given);
    hide(time_given);
    hide(split);
    hide(replace_given);
    hide(text_length_given);
    hide(substring_given);
    hide(trim_given);
    hide(subnet_given);
    hide(format_given);
    hide(format_time_given);
    match leaf {
        Leaf::Math | Leaf::Round => lemma_one_number(q, leaf, name, args, depth),
        Leaf::Time(_) | Leaf::Now | Leaf::Start | Leaf::End => {
            lemma_one_time(q, leaf, name, args, depth);
        },
        Leaf::Replace => lemma_one_replaced(q, args),
        Leaf::Pair(pair) => lemma_one_of_pair(q, pair, name, args),
        Leaf::Subnet => super::super::numbers::subnets::lemma_one_subnet(q, args),
        Leaf::Format => lemma_one_formatted(q, args),
        Leaf::Stamp => super::super::times::written::lemma_one_stamped(q, args),
        _ => {},
    }
}

} // verus!

/// The function of this module that a name is.
#[verus_spec(r => ensures r == leaf_of(name@))]
pub(super) fn leaf(name: &str) -> Option<Leaf> {
    if name == "length" {
        Some(Leaf::Length)
    } else if name == "urlDecode" {
        Some(Leaf::Url)
    } else if name == "base64Decode" {
        Some(Leaf::Base64)
    } else if name == "parseHexString" {
        Some(Leaf::Hex)
    } else if name == "now" {
        Some(Leaf::Now)
    } else if name == "start" {
        Some(Leaf::Start)
    } else if name == "end" {
        Some(Leaf::End)
    } else if name == "round" {
        Some(Leaf::Round)
    } else if name == "time:year" {
        Some(Leaf::Time(Shown::Date(DatePart::Year)))
    } else if name == "time:month" {
        Some(Leaf::Time(Shown::Date(DatePart::Month)))
    } else if name == "time:dayOfMonth" {
        Some(Leaf::Time(Shown::Date(DatePart::Day)))
    } else if name == "time:hour" {
        Some(Leaf::Time(Shown::Date(DatePart::Hour)))
    } else if name == "time:minute" {
        Some(Leaf::Time(Shown::Date(DatePart::Minute)))
    } else if name == "time:second" {
        Some(Leaf::Time(Shown::Date(DatePart::Second)))
    } else if name == "time:dayOfWeek" {
        Some(Leaf::Time(Shown::Date(DatePart::Weekday)))
    } else if name == "time:dayOfYear" {
        Some(Leaf::Time(Shown::Date(DatePart::Yearday)))
    } else if name == "time:dayOfWeekName" {
        Some(Leaf::Time(Shown::DayName))
    } else if name == "time:monthName" {
        Some(Leaf::Time(Shown::MonthName))
    } else if name == "time:millisecond" {
        Some(Leaf::Time(Shown::Millisecond))
    } else if name == "time:weekOfYear" {
        Some(Leaf::Time(Shown::Week))
    } else if math_of_one(name) {
        Some(Leaf::Math)
    } else if name == "text:length" {
        Some(Leaf::Characters)
    } else if name == "text:substring" {
        Some(Leaf::Substring)
    } else if name == "text:trim" {
        Some(Leaf::Trim)
    } else if name == "splitString" {
        Some(Leaf::Part)
    } else if name == "replace" {
        Some(Leaf::Replace)
    } else if name == "duration" {
        Some(Leaf::Lasting)
    } else if name == "subnet" {
        Some(Leaf::Subnet)
    } else if name == "array:length" {
        Some(Leaf::Count)
    } else if name == "concatArray" {
        Some(Leaf::Joined)
    } else if name == "beta:param" {
        Some(Leaf::Parameter)
    } else if name == "parseInt" {
        Some(Leaf::Integer)
    } else if name == "format" {
        Some(Leaf::Format)
    } else if name == "formatTime" {
        Some(Leaf::Stamp)
    } else {
        let of = pair(name)?;
        Some(Leaf::Pair(of))
    }
}

/// Whether a name is that of a `math:` function of one number.
#[verus_spec(r => ensures r == is_math_of_one(name@))]
fn math_of_one(name: &str) -> bool {
    proof! {
        letters!["math:abs" "math:arccos" "math:arcsin" "math:arctan" "math:ceil" "math:cos"
            "math:exp" "math:floor" "math:log" "math:log10" "math:log2" "math:sin" "math:sqrt"
            "math:tan" "math:mod" "math:pow" "math:arctan2"];
    }
    name == "math:abs"
        || name == "math:arccos"
        || name == "math:arcsin"
        || name == "math:arctan"
        || name == "math:ceil"
        || name == "math:cos"
        || name == "math:exp"
        || name == "math:floor"
        || name == "math:log"
        || name == "math:log10"
        || name == "math:log2"
        || name == "math:sin"
        || name == "math:sqrt"
        || name == "math:tan"
}

/// Whether a call of a function without parameters gives none.
#[verus_spec(r =>
    requires
        leaf_of(call.name@) matches Some(leaf) && (leaf is Now || leaf is Start || leaf is End),
        !call.stray,
    ensures
        r == takes(call.name@, args_of(*call)),
)]
fn fits_none(call: &Call) -> bool {
    let of = ["as"];
    proof! {
        lemma_parameters(call.name@);
        let n = of@;
        assert(n[0]@ == "as"@);
        lemma_only(*call, n);
    }
    call.only(&of)
}

/// Whether a call of a function of a field gives only that, once.
#[verus_spec(r =>
    requires
        leaf_of(call.name@) matches Some(leaf) && (leaf is Length || leaf is Url || leaf is Math),
        !call.stray,
    ensures
        r == takes(call.name@, args_of(*call)),
)]
fn fits_field(call: &Call) -> bool {
    let of = ["field", "as"];
    proof! {
        lemma_parameters(call.name@);
        let n = of@;
        assert(n[0]@ == "field"@ && n[1]@ == "as"@);
        lemma_only(*call, n);
    }
    call.only(&of)
}

/// The same of a function that decodes.
#[verus_spec(r =>
    requires
        leaf_of(call.name@) matches Some(leaf) && (leaf is Base64 || leaf is Hex),
        !call.stray,
    ensures
        r == takes(call.name@, args_of(*call)),
)]
fn fits_charset(call: &Call) -> bool {
    let of = ["field", "charset", "as"];
    proof! {
        lemma_parameters(call.name@);
        let n = of@;
        assert(n[0]@ == "field"@ && n[1]@ == "charset"@ && n[2]@ == "as"@);
        lemma_only(*call, n);
    }
    call.only(&of)
}

/// The same of a part of a time.
#[verus_spec(r =>
    requires
        leaf_of(call.name@) matches Some(leaf) && (leaf is Time),
        !call.stray,
    ensures
        r == takes(call.name@, args_of(*call)),
)]
fn fits_time(call: &Call) -> bool {
    let of = ["field", "timezone", "timezoneField", "as"];
    proof! {
        lemma_parameters(call.name@);
        let n = of@;
        assert(n[0]@ == "field"@ && n[1]@ == "timezone"@ && n[2]@ == "timezoneField"@ && n[3]@ == "as"@);
        lemma_only(*call, n);
    }
    call.only(&of)
}

/// The same of `round()`.
#[verus_spec(r =>
    requires
        leaf_of(call.name@) matches Some(leaf) && (leaf is Round),
        !call.stray,
    ensures
        r == takes(call.name@, args_of(*call)),
)]
fn fits_round(call: &Call) -> bool {
    let of = ["field", "how", "as"];
    proof! {
        lemma_parameters(call.name@);
        let n = of@;
        assert(n[0]@ == "field"@ && n[1]@ == "how"@ && n[2]@ == "as"@);
        lemma_only(*call, n);
    }
    call.only(&of)
}

/// The same of `text:length()`.
#[verus_spec(r =>
    requires
        leaf_of(call.name@) matches Some(leaf) && (leaf is Characters),
        !call.stray,
    ensures
        r == takes(call.name@, args_of(*call)),
)]
fn fits_string(call: &Call) -> bool {
    let of = ["string", "as"];
    proof! {
        lemma_parameters(call.name@);
        let n = of@;
        assert(n[0]@ == "string"@ && n[1]@ == "as"@);
        lemma_only(*call, n);
    }
    call.only(&of)
}

/// The same of `text:substring()`.
#[verus_spec(r =>
    requires
        leaf_of(call.name@) matches Some(leaf) && (leaf is Substring),
        !call.stray,
    ensures
        r == takes(call.name@, args_of(*call)),
)]
fn fits_places(call: &Call) -> bool {
    let of = ["string", "begin", "end", "as"];
    proof! {
        lemma_parameters(call.name@);
        let n = of@;
        assert(n[0]@ == "string"@ && n[1]@ == "begin"@ && n[2]@ == "end"@ && n[3]@ == "as"@);
        lemma_only(*call, n);
    }
    call.only(&of)
}

/// The same of `text:trim()`.
#[verus_spec(r =>
    requires
        leaf_of(call.name@) matches Some(leaf) && (leaf is Trim),
        !call.stray,
    ensures
        r == takes(call.name@, args_of(*call)),
)]
fn fits_mode(call: &Call) -> bool {
    let of = ["field", "mode", "as"];
    proof! {
        lemma_parameters(call.name@);
        let n = of@;
        assert(n[0]@ == "field"@ && n[1]@ == "mode"@ && n[2]@ == "as"@);
        lemma_only(*call, n);
    }
    call.only(&of)
}

/// The same of `splitString()`.
#[verus_spec(r =>
    requires
        leaf_of(call.name@) matches Some(leaf) && (leaf is Part),
        !call.stray,
    ensures
        r == takes(call.name@, args_of(*call)),
)]
fn fits_parts(call: &Call) -> bool {
    let of = ["field", "by", "index", "as"];
    proof! {
        lemma_parameters(call.name@);
        let n = of@;
        assert(n[0]@ == "field"@ && n[1]@ == "by"@ && n[2]@ == "index"@ && n[3]@ == "as"@);
        lemma_only(*call, n);
    }
    call.only(&of)
}

/// The same of `replace()`.
#[verus_spec(r =>
    requires
        leaf_of(call.name@) matches Some(leaf) && (leaf is Replace),
        !call.stray,
    ensures
        r == takes(call.name@, args_of(*call)),
)]
fn fits_replace(call: &Call) -> bool {
    let of = ["field", "regex", "replacement", "with", "flags", "as"];
    proof! {
        lemma_parameters(call.name@);
        let n = of@;
        assert(n[0]@ == "field"@ && n[1]@ == "regex"@ && n[2]@ == "replacement"@ && n[3]@ == "with"@ && n[4]@ == "flags"@ && n[5]@ == "as"@);
        lemma_only(*call, n);
    }
    call.only(&of)
}

/// The same of `duration()`.
#[verus_spec(r =>
    requires
        leaf_of(call.name@) matches Some(leaf) && (leaf is Lasting),
        !call.stray,
    ensures
        r == takes(call.name@, args_of(*call)),
)]
fn fits_lasting(call: &Call) -> bool {
    let of = ["duration", "as"];
    proof! {
        lemma_parameters(call.name@);
        let n = of@;
        assert(n[0]@ == "duration"@ && n[1]@ == "as"@);
        lemma_only(*call, n);
    }
    call.only(&of)
}

/// The same of a `math:` function of two numbers.
#[verus_spec(r =>
    requires
        leaf_of(call.name@) == Some(Leaf::Pair(pair)),
        !call.stray,
    ensures
        r == takes(call.name@, args_of(*call)),
)]
fn fits_pair(call: &Call, pair: Pair) -> bool {
    let of = match pair {
        Pair::Mod => ["field", "divisor", "as"],
        Pair::Pow => ["field", "exponent", "as"],
        Pair::Atan2 => ["y", "x", "as"],
    };
    proof! {
        lemma_parameters(call.name@);
        let n = of@;
        assert(n[0]@ == first_of(pair) && n[1]@ == second_of(pair) && n[2]@ == "as"@);
        lemma_only(*call, n);
    }
    call.only(&of)
}

/// The same of `array:length()`.
#[verus_spec(r =>
    requires
        leaf_of(call.name@) matches Some(leaf) && (leaf is Count),
        !call.stray,
    ensures
        r == takes(call.name@, args_of(*call)),
)]
fn fits_array(call: &Call) -> bool {
    let of = ["array", "as"];
    proof! {
        lemma_parameters(call.name@);
        let n = of@;
        assert(n[0]@ == "array"@ && n[1]@ == "as"@);
        lemma_only(*call, n);
    }
    call.only(&of)
}

/// The same of `concatArray()`.
#[verus_spec(r =>
    requires
        leaf_of(call.name@) matches Some(leaf) && (leaf is Joined),
        !call.stray,
    ensures
        r == takes(call.name@, args_of(*call)),
)]
fn fits_joined(call: &Call) -> bool {
    let of = ["field", "from", "to", "prefix", "separator", "suffix", "as"];
    proof! {
        lemma_parameters(call.name@);
        let n = of@;
        assert(n[0]@ == "field"@ && n[1]@ == "from"@ && n[2]@ == "to"@ && n[3]@ == "prefix"@ && n[4]@ == "separator"@ && n[5]@ == "suffix"@ && n[6]@ == "as"@);
        lemma_only(*call, n);
    }
    call.only(&of)
}

/// The same of `beta:param()`.
#[verus_spec(r =>
    requires
        leaf_of(call.name@) matches Some(leaf) && (leaf is Parameter),
        !call.stray,
    ensures
        r == takes(call.name@, args_of(*call)),
)]
fn fits_parameter(call: &Call) -> bool {
    let of = ["parameter", "as"];
    proof! {
        lemma_parameters(call.name@);
        let n = of@;
        assert(n[0]@ == "parameter"@ && n[1]@ == "as"@);
        lemma_only(*call, n);
    }
    call.only(&of)
}

/// Whether a call gives only parameters that its function has, each once.
#[verus_spec(r =>
    requires
        leaf_of(call.name@) == Some(leaf),
        !call.stray,
    ensures
        r == takes(call.name@, args_of(*call)),
)]
fn fits(call: &Call, leaf: Leaf) -> bool {
    match leaf {
        Leaf::Now | Leaf::Start | Leaf::End => fits_none(call),
        Leaf::Length | Leaf::Url | Leaf::Math => fits_field(call),
        Leaf::Base64 | Leaf::Hex => fits_charset(call),
        Leaf::Time(_) => fits_time(call),
        Leaf::Round => fits_round(call),
        Leaf::Characters => fits_string(call),
        Leaf::Substring => fits_places(call),
        Leaf::Trim => fits_mode(call),
        Leaf::Part => fits_parts(call),
        Leaf::Replace => fits_replace(call),
        Leaf::Lasting => fits_lasting(call),
        Leaf::Subnet => fits_subnet(call),
        Leaf::Count => fits_array(call),
        Leaf::Joined => fits_joined(call),
        Leaf::Parameter => fits_parameter(call),
        Leaf::Integer => fits_integer(call),
        Leaf::Format => fits_format(call),
        Leaf::Stamp => fits_stamp(call),
        Leaf::Pair(pair) => fits_pair(call, pair),
    }
}

/// The same of `formatTime()`.
#[verus_spec(r =>
    requires
        leaf_of(call.name@) matches Some(leaf) && (leaf is Stamp),
        !call.stray,
    ensures
        r == takes(call.name@, args_of(*call)),
)]
fn fits_stamp(call: &Call) -> bool {
    let of = ["format", "field", "locale", "timezone", "unit", "as"];
    proof! {
        lemma_parameters(call.name@);
        let n = of@;
        assert(n[0]@ == "format"@ && n[1]@ == "field"@ && n[2]@ == "locale"@ && n[3]@ == "timezone"@ && n[4]@ == "unit"@ && n[5]@ == "as"@);
        lemma_only(*call, n);
    }
    call.only(&of)
}

/// The same of `subnet()`.
#[verus_spec(r =>
    requires
        leaf_of(call.name@) matches Some(leaf) && (leaf is Subnet),
        !call.stray,
    ensures
        r == takes(call.name@, args_of(*call)),
)]
fn fits_subnet(call: &Call) -> bool {
    let of = ["field", "bits", "as"];
    proof! {
        lemma_parameters(call.name@);
        let n = of@;
        assert(n[0]@ == "field"@ && n[1]@ == "bits"@ && n[2]@ == "as"@);
        lemma_only(*call, n);
    }
    call.only(&of)
}

/// The same of `parseInt()`.
#[verus_spec(r =>
    requires
        leaf_of(call.name@) matches Some(leaf) && (leaf is Integer),
        !call.stray,
    ensures
        r == takes(call.name@, args_of(*call)),
)]
fn fits_integer(call: &Call) -> bool {
    let of = ["field", "radix", "endian", "as"];
    proof! {
        lemma_parameters(call.name@);
        let n = of@;
        assert(n[0]@ == "field"@ && n[1]@ == "radix"@ && n[2]@ == "endian"@ && n[3]@ == "as"@);
        lemma_only(*call, n);
    }
    call.only(&of)
}

/// The same of `format()`.
#[verus_spec(r =>
    requires
        leaf_of(call.name@) matches Some(leaf) && (leaf is Format),
        !call.stray,
    ensures
        r == takes(call.name@, args_of(*call)),
)]
fn fits_format(call: &Call) -> bool {
    let of = ["format", "field", "timezone", "as"];
    proof! {
        lemma_parameters(call.name@);
        let n = of@;
        assert(n[0]@ == "format"@ && n[1]@ == "field"@ && n[2]@ == "timezone"@ && n[3]@ == "as"@);
        lemma_only(*call, n);
    }
    call.only(&of)
}

/// The side that `text:trim()` writes, both when it writes none.
#[verus_spec(r =>
    ensures
        r matches Some(mode) ==> written_or(args_of(*call), "mode"@, "both"@) == Some(mode@),
        r is None ==> written_or(args_of(*call), "mode"@, "both"@) is None,
)]
fn mode_of(call: &Call) -> Option<String> {
    match given(call, "mode") {
        None => Some("both".to_owned()),
        Some(arg) => arg.literal(),
    }
}

/// The place in a text that a parameter of `text:substring()` writes.
#[verus_spec(r =>
    ensures
        ({
            let args = args_of(*call);
            match r {
                Written::LeftOut => argument(args, name@) is None,
                Written::Number(n) => argument(args, name@) is Some && written_int(written_of(args, name@)) == Some(n as int),
                Written::Other => argument(args, name@) is Some && written_int(written_of(args, name@)) is None,
            }
        }),
)]
pub(in crate::cql) fn place_of(call: &Call, name: &str) -> Written {
    let Some(arg) = given(call, name) else {
        return Written::LeftOut;
    };
    match arg.literal() {
        Some(written) => match read_number(written.as_str()) {
            Some(Read::Int(n)) => Written::Number(n),
            _ => Written::Other,
        },
        None => Written::Other,
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// What a function of this module gives, where that is said; where it is not, the call is
    /// the vendor's. A number is known only where the vendor is never asked: no page says
    /// what else it may answer.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
            leaf_of(call.name@) == Some(leaf),
        ensures
            final(self).as_before(*old(self)),
            r matches Some(v) ==> has_value(old(self).place(*cols), v.0, v.1, |q: Asked| call_value(q, *call, old(self).depth as nat)),
            r is None ==> is_the_vendors(old(self).place(*cols), *call, old(self).depth as nat),
        decreases room(old(self).depth as nat), 5nat,
    )]
    pub(super) fn leaf_worth(
        &mut self,
        leaf: Leaf,
        call: &Call,
        cols: &Columns,
    ) -> Option<(Term, Ty)> {
        proof_decl! {
            let ghost place = old(self).place(*cols);
            let ghost depth = old(self).depth as nat;
            let ghost args = args_of(*call);
        }
        // No filter's `!` and no argument that fits no parameter has a meaning here.
        if call.stray || call.negated || !as_is_a_name(call) {
            return None;
        }
        // No page has a parameter that is given twice: the value is the vendor's.
        if !fits(call, leaf) {
            return if gives_a_parameter_twice(call) {
                Some((self.boxed_worth(call, cols), Ty::Any))
            } else {
                None
            };
        }
        proof! {
            lemma_leaf(call.name@);
            assert forall|q: Asked| q.cols == place.cols implies #[trigger] call_value(q, *call, depth) == (match leaf_given(q, leaf, call.name@, args, depth) {
                Some(v) => v,
                None => vendors_worth(*call, depth)(q),
            }) by {
                assert(said_of(q, call.name@, args, depth) == leaf_given(q, leaf, call.name@, args, depth));
                assert(named_as(q, args));
            }
        }
        // Without an `index` it is the array of the parts, which a stage of its own writes.
        if let (Leaf::Part, None) = (leaf, given(call, "index")) {
            proof! {
                assert(argument(args, "index"@) is None);
                assert forall|q: Asked| leaf_given(q, leaf, call.name@, args, depth) is None by {}
            }
            return None;
        }
        let (made, ty) = match leaf {
            Leaf::Now => (self.now_value(cols, call.at), Ty::Num),
            Leaf::Start => (self.edge_value(true, cols, call.at), Ty::Num),
            Leaf::End => (self.edge_value(false, cols, call.at), Ty::Num),
            Leaf::Characters | Leaf::Substring | Leaf::Trim => {
                let boxed = self.boxed_worth(call, cols);
                (self.of_an_expression(leaf, call, cols, boxed), Ty::Any)
            }
            Leaf::Format => match self.format_term(call, cols) {
                // A conversion that is not proved yet.
                Formatted::Pending => return self.other_worth(call, cols),
                Formatted::Unsaid => (self.boxed_worth(call, cols), Ty::Any),
                // The box is made only where it is used: making one asks for the whole row.
                Formatted::Said(made, true) => {
                    proof_decl! { let ghost built = made; }
                    let boxed = self.boxed_worth(call, cols);
                    proof_decl! { let ghost asked = boxed; }
                    let r = self.hedged(made, true, boxed, cols, call.at);
                    proof! {
                        assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies
                            worth(w, r, s, call_value(q, *call, depth)) && one_string(call_value(q, *call, depth)) by {
                            assert(worth(w, asked, s, vendors_worth(*call, depth)(q)));
                            if !other(q, "parameter_default"@) {
                                assert(format_given(q, args) matches Some(v) && worth(w, built, s, v));
                            }
                        }
                    }
                    (r, Ty::Str)
                }
                Formatted::Said(made, false) => {
                    proof! {
                        assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies
                            worth(w, made, s, call_value(q, *call, depth)) && one_string(call_value(q, *call, depth)) by {
                            assert(format_given(q, args) matches Some(v) && worth(w, made, s, v));
                        }
                    }
                    (made, Ty::Str)
                }
            },
            Leaf::Count | Leaf::Joined | Leaf::Parameter => {
                let boxed = self.boxed_worth(call, cols);
                self.of_more(leaf, call, cols, boxed)
            }
            _ => {
                let boxed = self.boxed_worth(call, cols);
                self.leaf_or_box(leaf, call, cols, boxed)
            }
        };
        proof_decl! { let ghost first = made; }
        let r = placed::term(&self.s, made, call.at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies
                worth(w, r, s, call_value(q, *call, depth)) && one_string(call_value(q, *call, depth))
                    && (ty is Num ==> super::super::expr::counting(call_value(q, *call, depth))) by {
                assert(worth(w, first, s, call_value(q, *call, depth)));
            }
        }
        Some((r, ty))
    }

    /// Those that read more than the fields they are given.
    #[verus_spec(r =>
        requires
            leaf_of(call.name@) == Some(leaf),
            reads_more(leaf),
            has_value(old(self).place(*cols), boxed, Ty::Any, vendors_worth(*call, old(self).depth as nat)),
        ensures
            final(self).as_before(*old(self)),
            has_value(old(self).place(*cols), r.0, r.1, leaf_or_vendors(leaf, *call, old(self).depth as nat)),
    )]
    fn of_more(&mut self, leaf: Leaf, call: &Call, cols: &Columns, boxed: Term) -> (Term, Ty) {
        proof_decl! {
            let ghost place = old(self).place(*cols);
            let ghost depth = old(self).depth as nat;
            let ghost args = args_of(*call);
            let ghost asked = boxed;
        }
        let (r, ty) = match leaf {
            Leaf::Count => self.array_count(call, cols, boxed),
            Leaf::Joined => (self.joined_array(call, cols, boxed), Ty::Any),
            _ => (self.param_value(call, cols, boxed, call.at), Ty::Any),
        };
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies {
                let v = leaf_or_vendors(leaf, *call, depth)(q);
                worth(w, r, s, v) && one_string(v) && (ty is Num ==> super::super::expr::counting(v))
            } by {
                let v0 = vendors_worth(*call, depth)(q);
                assert(worth(w, asked, s, v0) && one_string(v0));
                if leaf is Count {
                    assert(array_length_given(q, args) matches Some(v) ==> one_string(v));
                }
                if leaf is Joined {
                    assert(concat_array_given(q, args) matches Some(v) ==> one_string(v));
                }
            }
        }
        (r, ty)
    }

    /// The functions of the characters of a text, which is an expression and stands one
    /// deeper than the call.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
            of_a_text(leaf),
            has_value(old(self).place(*cols), boxed, Ty::Any, vendors_worth(*call, old(self).depth as nat)),
        ensures
            final(self).as_before(*old(self)),
            has_value(old(self).place(*cols), r, Ty::Any, leaf_or_vendors(leaf, *call, old(self).depth as nat)),
        decreases room(old(self).depth as nat), 4nat,
    )]
    fn of_an_expression(&mut self, leaf: Leaf, call: &Call, cols: &Columns, boxed: Term) -> Term {
        proof_decl! {
            let ghost place = old(self).place(*cols);
            let ghost depth = old(self).depth as nat;
            let ghost args = args_of(*call);
            let ghost asked = boxed;
        }
        let name = match leaf {
            Leaf::Trim => "field",
            _ => "string",
        };
        let Some(arg) = given(call, name) else {
            proof! {
                assert forall|q: Asked| leaf_given(q, leaf, call.name@, args, depth) is None by {
                    lemma_text_gives(q, leaf, call.name@, args, depth);
                }
            }
            return boxed;
        };
        let value = self.part(arg, cols);
        proof_decl! { let ghost read = value; }
        let r = self.characters_of(leaf, call, value, boxed);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies {
                let v = leaf_or_vendors(leaf, *call, depth)(q);
                worth(w, r, s, v) && one_string(v)
            } by {
                assert(worth(w, asked, s, vendors_worth(*call, depth)(q)));
                assert(worth(w, read, s, expr_arg(q, *arg, depth + 1)));
                lemma_text_gives(q, leaf, call.name@, args, depth);
            }
        }
        r
    }

    /// What such a function gives for the value of its text.
    #[verus_spec(r =>
        requires
            of_a_text(leaf),
        ensures
            forall|w: World, s: Scope, v: Value, v0: Value|
                #![trigger worth(w, value, s, v), worth(w, boxed, s, v0)]
                worth(w, value, s, v) && one_string(v) && worth(w, boxed, s, v0) ==> worth(w, r, s,
                    match text_gives(leaf, args_of(*call), v) { Some(x) => x, None => v0 }),
            forall|v: Value| (#[trigger] text_gives(leaf, args_of(*call), v)) matches Some(x) ==> one_string(x),
    )]
    fn characters_of(&self, leaf: Leaf, call: &Call, value: Term, boxed: Term) -> Term {
        match leaf {
            Leaf::Characters => self.count_characters(value, boxed, call.at),
            Leaf::Trim => match mode_of(call) {
                Some(mode) => self.trim_characters(value, mode.as_str(), boxed, call.at),
                None => boxed,
            },
            _ => {
                let begin = match place_of(call, "begin") {
                    Written::LeftOut => Some(0),
                    Written::Number(n) => Some(n),
                    Written::Other => None,
                };
                match (begin, place_of(call, "end")) {
                    (Some(begin), Written::LeftOut) => {
                        self.cut_characters(value, begin, None, boxed, call.at)
                    }
                    (Some(begin), Written::Number(end)) => {
                        self.cut_characters(value, begin, Some(end), boxed, call.at)
                    }
                    _ => boxed,
                }
            }
        }
    }

    /// The same of those that are the vendor's for some values of a field.
    #[verus_spec(r =>
        requires
            leaf_of(call.name@) == Some(leaf),
            !(leaf is Now || leaf is Start || leaf is End),
            !of_a_text(leaf),
            !reads_more(leaf),
            !(leaf is Format),
            has_value(self.place(*cols), boxed, Ty::Any, vendors_worth(*call, self.depth as nat)),
        ensures
            has_value(self.place(*cols), r.0, r.1, leaf_or_vendors(leaf, *call, self.depth as nat)),
    )]
    fn leaf_or_box(&self, leaf: Leaf, call: &Call, cols: &Columns, boxed: Term) -> (Term, Ty) {
        proof_decl! {
            let ghost place = self.place(*cols);
            let ghost depth = self.depth as nat;
        }
        proof_decl! { let ghost asked = boxed; }
        let mut ty = Ty::Any;
        let r = match leaf {
            Leaf::Length => {
                // Its box is asked only for a parameter that has a default.
                if let Named::Field(_) = named(call, "field") {
                    ty = Ty::Num;
                }
                self.length(call, cols, boxed)
            }
            Leaf::Url => self.url_decode(call, cols, boxed),
            Leaf::Base64 => self.coded(call, cols, boxed, false),
            Leaf::Hex => self.coded(call, cols, boxed, true),
            Leaf::Time(part) => self.dated(call, cols, boxed, part),
            Leaf::Round => self.round(call, cols, boxed),
            Leaf::Math => self.math_one(call, cols, boxed),
            Leaf::Part => self.split_part(call, cols, boxed),
            Leaf::Subnet => self.subnet(call, cols, boxed),
            Leaf::Integer => self.parse_int(call, cols, boxed),
            Leaf::Stamp => {
                ty = Ty::Str;
                self.formatted_time(call, cols, boxed)
            }
            Leaf::Replace => self.replace(call, cols, boxed),
            Leaf::Pair(pair) => self.math_two(pair, call, cols, boxed),
            Leaf::Lasting => match lasting(call) {
                Some(millis) => {
                    ty = Ty::Num;
                    self.whole(millis, call.at)
                }
                None => boxed,
            },
            Leaf::Now
            | Leaf::Start
            | Leaf::End
            | Leaf::Characters
            | Leaf::Substring
            | Leaf::Trim
            | Leaf::Count
            | Leaf::Joined
            | Leaf::Parameter
            | Leaf::Format => boxed,
        };
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies {
                let v = leaf_or_vendors(leaf, *call, depth)(q);
                worth(w, r, s, v) && one_string(v) && (ty is Num ==> super::super::expr::counting(v))
            } by {
                let v0 = vendors_worth(*call, depth)(q);
                assert(worth(w, asked, s, v0) && one_string(v0));
                if leaf is Part {
                    super::super::edits::parts::lemma_part_given(q, args_of(*call));
                }
                if leaf is Replace {
                    super::super::edits::replaced::lemma_replaced_given(q, args_of(*call));
                }
                if leaf is Integer {
                    super::super::seen::lemma_seen(place, q, w, s);
                    assert(vendors(w.env));
                    super::super::numbers::based::lemma_one_parsed(q, args_of(*call));
                } else {
                    lemma_one_string_given(q, leaf, call.name@, args_of(*call), depth);
                }
            }
        }
        (r, ty)
    }
}
