//! The value of a function that is no filter: which definition says it, what the
//! definitions share, and those of the functions that choose or gather values.
//!
//! The rows are `data/catalogs/cql/mir/functions.toml`; a page is
//! `functions-<name>.html` of LogScale's. Each function `x` has `x_given`, which
//! binds its arguments and is `None` where they have no meaning of their own:
//! then the call is a box, the vendor's answer, asked by its name, of the event
//! and of the values of its arguments ([`vendors_value`]). What `x_given`
//! computes from the values is `x_of`, or stands in `x_given` where it is one
//! expression.
#[cfg(verus_keep_ghost)]
use crate::cql::seen::parameter_said;
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{Arg, Call, Expr, Given, Kind};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::int_value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Match, decimal, fits, joined, read_number, split};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column, listed, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::format::format_given;
#[cfg(verus_keep_ghost)]
use super::numbers::{
    bitfield_array_given, bitfield_given, distance_given, duration_given, entropy_given,
    geohash_given, math_given, parse_int_given, round_given, subnet_given,
};
#[cfg(verus_keep_ghost)]
use super::texts::{
    base64_given, hash_given, hex_given, length_given, lower_given, replace_given, substring_given,
    text_length_given, trim_given, url_given, written_of, written_or,
};
#[cfg(verus_keep_ghost)]
use super::times::{format_time_given, parse_timestamp_given, time_given, time_part_of};
#[cfg(verus_keep_ghost)]
use super::{
    Asked, DEPTH, ELEMENTS, Ty, arg_truth, arg_value, args_of, argument, array_name, column_of,
    dialect, element, element_field, expr_arg, field, field_named, field_of, flag, form_args,
    items_of, list_column, literal, literal_of, millis, module_flags, open_name, parameter_of,
    room, takes_field, ticked, told_value, unsaid_value,
};
#[cfg(verus_keep_ghost)]
use crate::told::{answer, there};

verus! {

// ---- The value of a call
/// The value of a function that is no filter. No filter's `!` and no argument
/// that fits no parameter has a meaning here.
pub open spec fn call_value(q: Asked, call: Call, depth: nat) -> Value
    decreases room(depth), 3nat, 0nat,
{
    if depth >= DEPTH {
        unsaid_value(q, "expression"@, call.at)
    } else {
        let name = call.name@;
        let args = args_of(call);
        let of = if !call.stray && !call.negated && takes(name, args) && named_as(q, args) {
            given(q, name, args, depth)
        } else {
            None
        };
        match of {
            Some(v) => v,
            None => vendors_value(q, name, args, call.at, depth),
        }
    }
}

/// What a function says of its arguments.
pub open spec fn given(q: Asked, name: Text, args: Seq<(Text, Arg)>, depth: nat) -> Option<Value>
    decreases room(depth), 2nat, 1nat,
{
    if name == "if"@ {
        if_given(q, args, depth)
    } else if name == "coalesce"@ {
        coalesce_given(q, args, depth)
    } else if name == "concat"@ {
        concat_given(q, args)
    } else if name == "concatArray"@ {
        concat_array_given(q, args)
    } else if name == "getField"@ {
        get_field_given(q, args)
    } else if name == "beta:param"@ {
        param_given(q, args)
    } else if name == "now"@ {
        Some(millis(Value::Time(q.now)))
    } else if name == "start"@ {
        Some(window_value(q.start))
    } else if name == "end"@ {
        Some(window_value(q.end))
    } else if name == "array:length"@ {
        array_length_given(q, args)
    } else if name == "splitString"@ {
        split_string_given(q, args)
    } else if name == "format"@ {
        format_given(q, args)
    } else if name == "formatTime"@ {
        format_time_given(q, args)
    } else if name == "parseTimestamp"@ {
        parse_timestamp_given(q, args)
    } else if time_part_of(name) is Some {
        time_given(q, time_part_of(name)->0, args)
    } else if name == "lower"@ || name == "upper"@ {
        lower_given(q, name == "upper"@, args)
    } else if name == "length"@ {
        length_given(q, args)
    } else if name == "text:length"@ {
        text_length_given(q, args, depth)
    } else if name == "replace"@ {
        replace_given(q, args)
    } else if name == "urlDecode"@ {
        url_given(q, args)
    } else if name == "crypto:md5"@ || name == "crypto:sha1"@ || name == "crypto:sha256"@ {
        hash_given(q, name, args)
    } else if name == "base64Decode"@ {
        base64_given(q, args)
    } else if name == "parseHexString"@ {
        hex_given(q, args)
    } else if name == "text:substring"@ {
        substring_given(q, args, depth)
    } else if name == "text:trim"@ {
        trim_given(q, args, depth)
    } else if name == "round"@ {
        round_given(q, args)
    } else if name == "parseInt"@ {
        parse_int_given(q, args)
    } else if name == "shannonEntropy"@ {
        entropy_given(q, args)
    } else if name == "duration"@ {
        duration_given(q, args)
    } else if name == "subnet"@ {
        subnet_given(q, args)
    } else if name == "geohash"@ {
        geohash_given(q, args)
    } else if name == "geography:distance"@ {
        distance_given(q, args)
    } else if name == "bitfield:extractFlagsAsString"@ {
        bitfield_given(q, args)
    } else if name == "bitfield:extractFlagsAsArray"@ {
        bitfield_array_given(q, args)
    } else {
        math_given(q, name, args)
    }
}

// ---- What is known of a value
/// The functions whose value is a number that they compute, the `math:` ones
/// first.
pub open spec fn gives_number(name: Text) -> bool {
    ||| name.len() > 5 && name.take(5) == "math:"@
    ||| time_part_of(name) matches Some(part) && !(part is DayName || part is MonthName)
    ||| name == "length"@
    ||| name == "text:length"@
    ||| name == "text:positionOf"@
    ||| name == "text:editDistance"@
    ||| name == "hash"@
    ||| name == "parseInt"@
    ||| name == "round"@
    ||| name == "parseTimestamp"@
    ||| name == "duration"@
    ||| name == "array:length"@
    ||| name == "shannonEntropy"@
    ||| name == "geography:distance"@
    ||| name == "now"@
    ||| name == "start"@
    ||| name == "end"@
}

/// What is known of it before there is a row: by the function's name, also
/// where the call is a box. Only a number is known. A text that a function
/// makes is a value like a field's ("no types associated with values at
/// runtime", syntax-expressions), not one "that the query writes"
/// ([`Ty::Str`]): `==` reads it as it reads a field. `if`, `coalesce`,
/// `getField` and `beta:param` give what their arguments hold.
pub open spec fn call_kind(q: Asked, call: Call) -> Ty {
    if gives_number(call.name@) {
        Ty::Num
    } else {
        Ty::Any
    }
}

// ---- Arguments
/// The parameters of a function (`data/catalogs/cql/functions.toml`), without
/// `as`.
pub open spec fn has_parameter(name: Text, of: Text) -> bool {
    if name == "if"@ {
        of == "condition"@ || of == "then"@ || of == "else"@
    } else if name == "coalesce"@ {
        of == "expressions"@ || of == "ignoreEmpty"@
    } else if name == "concat"@ {
        of == "field"@
    } else if name == "concatArray"@ {
        of == "field"@ || of == "from"@ || of == "to"@ || of == "prefix"@ || of == "separator"@
            || of == "suffix"@
    } else if name == "getField"@ {
        of == "source"@
    } else if name == "beta:param"@ {
        of == "parameter"@
    } else if name == "array:length"@ {
        of == "array"@
    } else if name == "splitString"@ {
        of == "field"@ || of == "by"@ || of == "index"@
    } else if name == "format"@ {
        of == "format"@ || of == "field"@ || of == "timezone"@
    } else if name == "formatTime"@ {
        of == "format"@ || of == "field"@ || of == "locale"@ || of == "timezone"@ || of == "unit"@
    } else if name == "parseTimestamp"@ {
        of == "format"@ || of == "field"@ || of == "timezone"@ || of == "timezoneField"@ || of
            == "timezoneAs"@ || of == "addErrors"@ || of == "caseSensitive"@
    } else if time_part_of(name) is Some {
        of == "field"@ || of == "timezone"@ || of == "timezoneField"@
    } else if name == "lower"@ {
        of == "field"@ || of == "locale"@ || of == "type"@
    } else if name == "upper"@ {
        of == "field"@ || of == "locale"@
    } else if name == "text:length"@ {
        of == "string"@
    } else if name == "replace"@ {
        of == "regex"@ || of == "with"@ || of == "replacement"@ || of == "field"@ || of == "flags"@
    } else if name == "base64Decode"@ || name == "parseHexString"@ {
        of == "field"@ || of == "charset"@
    } else if name == "text:substring"@ {
        of == "string"@ || of == "begin"@ || of == "end"@
    } else if name == "text:trim"@ {
        of == "field"@ || of == "mode"@
    } else if name == "round"@ {
        of == "field"@ || of == "how"@
    } else if name == "parseInt"@ {
        of == "field"@ || of == "radix"@ || of == "endian"@
    } else if name == "duration"@ {
        of == "duration"@
    } else if name == "subnet"@ {
        of == "field"@ || of == "bits"@
    } else if name == "geohash"@ {
        of == "lat"@ || of == "lon"@ || of == "precision"@
    } else if name == "geography:distance"@ {
        of == "lat1"@ || of == "lat2"@ || of == "lon1"@ || of == "lon2"@
    } else if name == "bitfield:extractFlagsAsString"@ {
        of == "field"@ || of == "flagNames"@ || of == "separator"@
    } else if name == "bitfield:extractFlagsAsArray"@ {
        of == "field"@ || of == "flagNames"@ || of == "asArray"@
    } else if name == "math:mod"@ {
        of == "field"@ || of == "divisor"@
    } else if name == "math:pow"@ {
        of == "field"@ || of == "exponent"@
    } else if name == "math:arctan2"@ {
        of == "x"@ || of == "y"@
    } else if name == "now"@ || name == "start"@ || name == "end"@ {
        false
    } else {
        // `length`, `urlDecode`, `crypto:*`, `shannonEntropy` and the other
        // `math:*`.
        of == "field"@
    }
}

/// Whether each argument is of a parameter the function has, and none twice. No
/// page says that a parameter may be given twice (function-operation-parameters
/// is silent), so `crypto:md5(field=a, field=b)` is the vendor's, as `as` twice
/// is; a list is written `field=[a, b]`.
pub open spec fn takes(name: Text, args: Seq<(Text, Arg)>) -> bool {
    &&& forall|i: int|
        0 <= i < args.len() ==> (#[trigger] args[i]).0 == "as"@ || has_parameter(name, args[i].0)
    &&& forall|i: int, j: int|
        0 <= i < j < args.len() ==> (#[trigger] args[i]).0 != (#[trigger] args[j]).0
}

/// Whether `as`, where there is one, is a name. A saved search's `?p` is none: which column
/// is written is then known when the query runs.
pub open spec fn named_as(q: Asked, args: Seq<(Text, Arg)>) -> bool {
    argument(args, "as"@) matches Some(arg) ==> parameter_of(arg) is None && field_named(
        q,
        arg,
    ) is Some
}

/// The values of the arguments in the order written: what a box of a call is
/// told beside what [`super::form_args`] tells it of the event and the call's
/// text, of a filter ([`super::boxed_call`]) and of a value ([`vendors_value`]).
///
/// An argument is worth what [`told_value`] says: the name of a field, where the
/// parameter takes one, that field's value; `[…]` the list of its items' values; a
/// bare word behind another parameter its own text; a pattern in the place of a field, `{ … }` and `name: { … }` the vendor's answer for that
/// form, asked of the event and the form's text; `field := value` the value;
/// and the attributes behind a `{ … }` nothing.
pub open spec fn arg_values(q: Asked, function: Text, args: Seq<(Text, Arg)>, depth: nat) -> Seq<
    Value,
>
    decreases room(depth), 0nat, 0nat,
{
    if depth >= DEPTH {
        Seq::empty()
    } else {
        Seq::new(
            args.len(),
            |i: int|
                if 0 <= i < args.len() {
                    told_value(q, takes_field(function, args[i].0), args[i].1, depth + 1)
                } else {
                    Value::Missing
                },
        )
    }
}

/// The vendor's answer for a call: asked by the function's name, told the event
/// and the call's text as a box of a form is ([`super::form_args`]), and the
/// values of its arguments, as a filter's box is. An answer may so differ from
/// one event to the next though the arguments' values do not: `getField(foo)`
/// reads the field whose name `foo` holds, and `lower(field=x, locale="tr")`
/// the field `x` (functions-getfield, functions-lower). One that fails gives
/// none.
pub open spec fn vendors_value(
    q: Asked,
    name: Text,
    args: Seq<(Text, Arg)>,
    at: ByteSpan,
    depth: nat,
) -> Value
    decreases room(depth), 1nat, 0nat,
{
    one(answer(q.env, name, form_args(q, at) + arg_values(q, name, args, depth)))
}

/// The value of an argument that is an expression; none where the parameter is
/// not given.
pub open spec fn of_arg(q: Asked, args: Seq<(Text, Arg)>, name: Text, depth: nat) -> Value
    decreases room(depth), 1nat, 0nat,
{
    match argument(args, name) {
        Some(arg) => if depth >= DEPTH {
            Value::Missing
        } else {
            expr_arg(q, arg, depth + 1)
        },
        None => Value::Missing,
    }
}

/// Whether it holds as a condition.
pub open spec fn truth_of(q: Asked, args: Seq<(Text, Arg)>, name: Text, depth: nat) -> bool
    decreases room(depth), 1nat, 0nat,
{
    match argument(args, name) {
        Some(arg) => depth < DEPTH && arg_truth(q, arg, depth + 1),
        None => false,
    }
}

/// The values of some arguments that are expressions.
pub open spec fn each_value(q: Asked, of: Seq<Arg>, depth: nat) -> Seq<Value>
    decreases room(depth), 1nat, 0nat,
{
    if depth >= DEPTH {
        Seq::empty()
    } else {
        Seq::new(
            of.len(),
            |i: int|
                if 0 <= i < of.len() {
                    expr_arg(q, of[i], depth + 1)
                } else {
                    Value::Missing
                },
        )
    }
}

/// The items of every argument of a parameter that takes a list, in order.
pub open spec fn all_items(args: Seq<(Text, Arg)>, name: Text) -> Seq<Arg>
    decreases args.len(),
{
    if args.len() == 0 {
        Seq::empty()
    } else {
        (if args[0].0 == name {
            items_of(args[0].1)
        } else {
            Seq::empty()
        }) + all_items(args.skip(1), name)
    }
}

/// The fields that some arguments name.
pub open spec fn names_of(q: Asked, of: Seq<Arg>) -> Seq<Text> {
    of.map_values(|arg: Arg| field_named(q, arg)->0)
}

/// The values of the fields of a list parameter; none where it has no item or
/// one names no field.
pub open spec fn listed_fields(q: Asked, args: Seq<(Text, Arg)>, name: Text) -> Option<Seq<Value>> {
    let of = all_items(args, name);
    if of.len() > 0 && super::fields(q, of) {
        Some(names_of(q, of).map_values(|at: Text| field(q, at)))
    } else {
        None
    }
}

/// The value of the field that a parameter names, or of the one it has when left
/// out; none where the argument names no field.
pub open spec fn field_value(
    q: Asked,
    args: Seq<(Text, Arg)>,
    name: Text,
    left_out: Text,
) -> Option<Value> {
    match argument(args, name) {
        None => Some(field(q, left_out)),
        Some(arg) => match field_named(q, arg) {
            Some(at) => Some(field(q, at)),
            None => None,
        },
    }
}

/// The value of the field that a required parameter names.
pub open spec fn named_value(q: Asked, args: Seq<(Text, Arg)>, name: Text) -> Option<Value> {
    match field_of(q, args, name) {
        Some(at) => Some(field(q, at)),
        None => None,
    }
}

/// The literal of a parameter that has a value when left out.
pub open spec fn literal_or(q: Asked, args: Seq<(Text, Arg)>, name: Text, left_out: Text) -> Option<
    Text,
> {
    match argument(args, name) {
        None => Some(left_out),
        Some(arg) => literal(q, arg),
    }
}

/// The whole number a literal writes.
pub open spec fn written_int(of: Option<Text>) -> Option<int> {
    match of {
        Some(s) => match read_number(s) {
            Some(Value::Int(n)) => Some(n),
            _ => None,
        },
        None => None,
    }
}

/// A value's text; empty where it has none.
pub open spec fn text_or_empty(v: Value) -> Text {
    match as_text(v) {
        Some(s) => s,
        None => Seq::empty(),
    }
}

// ---- if, coalesce, concat
/// `if()` (functions-if): "condition", "then" and "else" are expressions, and
/// each is needed.
pub open spec fn if_given(q: Asked, args: Seq<(Text, Arg)>, depth: nat) -> Option<Value>
    decreases room(depth), 2nat, 0nat,
{
    if argument(args, "condition"@) is Some && argument(args, "then"@) is Some && argument(
        args,
        "else"@,
    ) is Some {
        Some(
            if truth_of(q, args, "condition"@, depth) {
                of_arg(q, args, "then"@, depth)
            } else {
                of_arg(q, args, "else"@, depth)
            },
        )
    } else {
        None
    }
}

/// The first value that is there and, unless empty ones count, is not empty
/// (functions-coalesce, `ignoreEmpty`).
pub open spec fn first_of(values: Seq<Value>, skip_empty: bool) -> Value
    decreases values.len(),
{
    if values.len() == 0 {
        Value::Missing
    } else if there(values[0]) && !(skip_empty && as_text(values[0]) == Some(
        Seq::<char>::empty(),
    )) {
        values[0]
    } else {
        first_of(values.skip(1), skip_empty)
    }
}

/// `coalesce()` (functions-coalesce): `ignoreEmpty` is `true` when left out.
pub open spec fn coalesce_given(q: Asked, args: Seq<(Text, Arg)>, depth: nat) -> Option<Value>
    decreases room(depth), 2nat, 0nat,
{
    let of = all_items(args, "expressions"@);
    match flag(q, args, "ignoreEmpty"@, true) {
        Some(skip) => if of.len() > 0 {
            Some(first_of(each_value(q, of, depth), skip))
        } else {
            None
        },
        None => None,
    }
}

/// The texts of those of some values that have one.
pub open spec fn texts_of(values: Seq<Value>) -> Seq<Text>
    decreases values.len(),
{
    if values.len() == 0 {
        Seq::empty()
    } else {
        (match as_text(values[0]) {
            Some(s) => seq![s],
            None => Seq::empty(),
        }) + texts_of(values.skip(1))
    }
}

/// `concat()`: the texts one after another, one that is missing left out; no
/// value where all are (`functions.toml`, `concat`: `missing` is "spread" but
/// for all).
pub open spec fn concat_of(values: Seq<Value>) -> Value {
    let texts = texts_of(values);
    if texts.len() == 0 {
        Value::Missing
    } else {
        Value::Str(joined(texts, Seq::empty()))
    }
}

/// A character that may begin an identifier: "a sequence of alphanumerical
/// characters that starts with a letter, an underscore (_), @, or #"
/// (syntax-array). The letters are those of A to Z.
pub open spec fn begins_name(c: char) -> bool {
    ('a' <= c <= 'z') || ('A' <= c <= 'Z') || c == '_' || c == '@' || c == '#'
}

/// A character that may follow in an identifier: a letter, a digit or an
/// underscore, which field names "can be unquoted if they contain only"
/// (syntax-datatypes-detail-fieldname).
pub open spec fn in_name(c: char) -> bool {
    ('a' <= c <= 'z') || ('A' <= c <= 'Z') || ('0' <= c <= '9') || c == '_'
}

/// Whether the rest of a text, from `i` on, ends a path of syntax-array's
/// grammar: "a valid array-prefix followed by a member operator and an
/// identifier", or "followed by an array entry … an index surrounded by square
/// brackets". `state` is what has just been read: 0 a `.` or nothing, so that an
/// identifier is due; 1 a character of an identifier; 2 a `[`; 3 a digit of an
/// index; 4 a `]`.
pub open spec fn path_from(s: Text, i: nat, state: nat) -> bool
    decreases s.len() - i,
{
    if i >= s.len() {
        state == 1 || state == 4
    } else {
        let c = s[i as int];
        let next: Option<nat> = if state == 0 {
            if begins_name(c) {
                Some(1)
            } else {
                None
            }
        } else if state == 1 && in_name(c) {
            Some(1)
        } else if (state == 1 || state == 4) && c == '.' {
            Some(0)
        } else if (state == 1 || state == 4) && c == '[' {
            Some(2)
        } else if (state == 2 || state == 3) && '0' <= c <= '9' {
            Some(3)
        } else if state == 3 && c == ']' {
            Some(4)
        } else {
            None
        };
        match next {
            Some(n) => path_from(s, i + 1, n),
            None => false,
        }
    }
}

/// Whether a text is a field's path: identifiers joined by `.` and indices in
/// brackets, as `in.others[1].d`.
#[verifier::opaque]
pub open spec fn field_path(s: Text) -> bool {
    path_from(s, 0, 0)
}

/// Whether an item is a quoted text that is no field's path, such as `"/"`,
/// `"http://"`, `" at "` or `"user name"`.
pub open spec fn no_path(arg: Arg) -> bool {
    arg.is matches Given::Expr(x) && (x.is matches Kind::Text(s) && !field_path(s@))
}

/// `concat()` (functions-concat): of fields. "The function is not capable of
/// combining arbitrary strings, or concatenating strings and fields together":
/// of `concat([field1,"/",field2], as=combined)` the page says "The following
/// will not work", and of `concat([dirname,"/",filename],as=pathname)` "This
/// will raise an error". Yet a quoted item of its worked examples is a field:
/// `"in.a"`, `"in.b.c"`, `"in.others[1].d"`, `"x.key.others[0]"`, each a path
/// of syntax-array's grammar. A quoted item is so read as a field where it is
/// such a path ([`field_path`]), and is the vendor's where it is not.
pub open spec fn concat_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    let of = all_items(args, "field"@);
    if exists|i: int| 0 <= i < of.len() && no_path(#[trigger] of[i]) {
        None
    } else {
        match listed_fields(q, args, "field"@) {
            Some(values) => Some(concat_of(values)),
            None => None,
        }
    }
}

// ---- Arrays
/// The element of an array at an index, for one that is read from the index
/// `from`: an element of a list the query made, or one of the event's fields
/// `a[0]`, of which the first [`ELEMENTS`] are read.
pub open spec fn indexed(q: Asked, array: Text, at: int) -> Option<Value> {
    if q.cols.lists.contains(list_column(array)) {
        element(q, array, at)
    } else if 0 <= at < ELEMENTS && there(field(q, element_field(array, at))) {
        Some(field(q, element_field(array, at)))
    } else {
        None
    }
}

/// The elements from the index `at` to `last`, "If some index is missing, the
/// concatenation stops with the previous index" (functions-concatarray).
pub open spec fn run_from(q: Asked, array: Text, at: int, last: int) -> Seq<Value>
    decreases last + 1 - at,
{
    if at < 0 || at > last {
        Seq::empty()
    } else {
        match indexed(q, array, at) {
            Some(v) => seq![v] + run_from(q, array, at + 1, last),
            None => Seq::empty(),
        }
    }
}

/// The last index there can be.
pub open spec fn last_index(q: Asked, array: Text) -> int {
    if q.cols.lists.contains(list_column(array)) {
        listed(column(Value::Map(q.row), list_column(array))).len() - 1
    } else {
        ELEMENTS - 1
    }
}

/// The joined elements; no value where the first is missing, nor of a run that no number
/// of a module's counts, past 2^63.
pub open spec fn concat_array_of(
    values: Seq<Value>,
    prefix: Text,
    separator: Text,
    suffix: Text,
) -> Value {
    if values.len() == 0 || !fits(values.len() as int) {
        Value::Missing
    } else {
        Value::Str(
            prefix + joined(values.map_values(|v: Value| text_or_empty(v)), separator) + suffix,
        )
    }
}

/// `concatArray()` (functions-concatarray): `from` is 0, "to" is "Last array
/// index to include … Must be equal to or larger than from"; `field` is the
/// array's "Base name", without `[]`. A number or a text that a saved search's `?p`
/// gives is the vendor's ([`written_of`]).
pub open spec fn concat_array_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    let empty = Seq::<char>::empty();
    let from = if argument(args, "from"@) is Some {
        written_int(written_of(args, "from"@))
    } else {
        Some(0int)
    };
    let to = if argument(args, "to"@) is Some {
        written_int(written_of(args, "to"@))
    } else {
        None
    };
    match (
        field_of(q, args, "field"@),
        from,
        written_or(args, "prefix"@, empty),
        written_or(args, "separator"@, empty),
        written_or(args, "suffix"@, empty),
    ) {
        (Some(array), Some(from), Some(prefix), Some(separator), Some(suffix)) => if (array.len()
            > 0 && array.last() == ']') || from < 0 || (argument(args, "to"@) is Some && !(
        to matches Some(to) && from <= to)) {
            None
        } else {
            let last = match to {
                Some(to) => to,
                None => last_index(q, array),
            };
            Some(concat_array_of(run_from(q, array, from, last), prefix, separator, suffix))
        },
        _ => None,
    }
}

/// Whether a text names a field that is no array: it has no bracket, as in the page's
/// `array:length("#kind")`.
pub open spec fn names_no_array(s: Text) -> bool {
    s.len() > 0 && !s.contains('[') && !s.contains(']')
}

/// `array:length()` (functions-array-length): how many elements there are before
/// the first gap. The array is named with `[]`; "if applied to non-array input fields,
/// the function returns 0". No number of a module's counts past 2^63, as `int_value` has
/// it.
pub open spec fn array_length_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    match (array_name(q, args), written_of(args, "array"@)) {
        (Some(array), _) => Some(
            int_value(run_from(q, array, 0, last_index(q, array)).len() as int),
        ),
        (None, Some(s)) => if names_no_array(s) {
            Some(Value::Int(0))
        } else {
            None
        },
        (None, None) => None,
    }
}

// ---- splitString
/// The parts of a text between matches, from `at` on, empty ones kept.
pub open spec fn segments(s: Text, found: Seq<Match>, at: nat) -> Seq<Text>
    decreases found.len(),
{
    if found.len() == 0 || !(at <= found[0].start <= found[0].end <= s.len()) {
        if at <= s.len() {
            seq![s.skip(at as int)]
        } else {
            seq![Seq::empty()]
        }
    } else {
        seq![s.subrange(at as int, found[0].start as int)] + segments(
            s,
            found.skip(1),
            found[0].end,
        )
    }
}

/// The part at an index, "negative from the end"; none past either end.
pub open spec fn part_at(parts: Seq<Text>, index: int) -> Value {
    let at = if index < 0 {
        parts.len() + index
    } else {
        index
    };
    if 0 <= at < parts.len() {
        Value::Str(parts[at])
    } else {
        Value::Missing
    }
}

/// What `splitString()` gives of the parts of a text: the one at `index`, or
/// without it the array of them all. The page does not say whether an empty
/// part at either end of the text stays, so that is the vendor's.
pub open spec fn split_of(parts: Seq<Text>, index: Option<int>) -> Option<Value> {
    if parts.len() == 0 || parts.first().len() == 0 || parts.last().len() == 0 {
        None
    } else {
        Some(
            match index {
                Some(index) => part_at(parts, index),
                None => Value::List(parts.map_values(|part: Text| Value::Str(part))),
            },
        )
    }
}

/// Whether a character is one of the ASCII punctuation, which a `\` before it makes
/// itself in a regular expression.
pub open spec fn ascii_punctuation(c: char) -> bool {
    ('!' <= c <= '/') || (':' <= c <= '@') || ('[' <= c <= '`') || ('{' <= c <= '~')
}

/// Whether a character is one that a regular expression reads as more than itself.
pub open spec fn regex_meta(c: char) -> bool {
    c == '.' || c == '*' || c == '+' || c == '?' || c == '(' || c == ')' || c == '[' || c == ']'
        || c == '{' || c == '}' || c == '|' || c == '^' || c == '$'
}

/// The text that a regular expression matches, from a place on, where it matches
/// one text only: each character stands for itself, and `\t`, `\n` and a `\`
/// before punctuation for a tab, a line feed and that punctuation.
pub open spec fn plain_from(by: Text, at: nat) -> Option<Text>
    decreases by.len() - at,
{
    if at >= by.len() {
        Some(Seq::empty())
    } else if by[at as int] == '\\' {
        if at + 1 >= by.len() {
            None
        } else {
            let d = by[at as int + 1];
            let c = if d == 't' {
                Some('\t')
            } else if d == 'n' {
                Some('\n')
            } else if ascii_punctuation(d) {
                Some(d)
            } else {
                None
            };
            match (c, plain_from(by, at + 2)) {
                (Some(c), Some(rest)) => Some(seq![c] + rest),
                _ => None,
            }
        }
    } else if regex_meta(by[at as int]) {
        None
    } else {
        match plain_from(by, at + 1) {
            Some(rest) => Some(seq![by[at as int]] + rest),
            None => None,
        }
    }
}

/// The text that a pattern matches where it matches one, not empty.
pub open spec fn plain_text(by: Text) -> Option<Text> {
    match plain_from(by, 0) {
        Some(t) => if t.len() > 0 {
            Some(t)
        } else {
            None
        },
        None => None,
    }
}

/// `splitString()` with an `index` (functions-splitstring): `by` is a regular
/// expression, the field `@rawstring` when left out. Where it matches one text
/// only, as `/` or `\|`, every part is a stretch between two occurrences of that
/// text, from the left, none overlapping the other, as the module's `split` cuts. A
/// pattern of more is the vendor's, with a match of nothing that no page speaks of,
/// and so is a call without an `index`, whose array is a stage's (`split()`).
pub open spec fn split_string_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    match (
        written_int(written_of(args, "index"@)),
        written_of(args, "by"@),
        field_value(q, args, "field"@, "@rawstring"@),
    ) {
        (Some(index), Some(by), Some(v)) => match plain_text(by) {
            Some(plain) => match as_text(v) {
                None => Some(Value::Missing),
                Some(s) => split_of(split(s, plain), Some(index)),
            },
            None => None,
        },
        _ => None,
    }
}

/// `splitString()` without an `index`: the list of the parts, read as
/// [`split_string_given`] reads them. An event without the field gives `Missing`.
pub open spec fn split_string_parts(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    match (written_of(args, "by"@), field_value(q, args, "field"@, "@rawstring"@)) {
        (Some(by), Some(v)) => match plain_text(by) {
            Some(plain) => match as_text(v) {
                None => Some(Value::Missing),
                Some(s) => split_of(split(s, plain), None),
            },
            None => None,
        },
        _ => None,
    }
}

// ---- getField, beta:param, now, start, end
/// `getField()` (functions-getfield): "the column a literal names". "It takes
/// expressions as input", so a bare `getField(a)` reads the field whose name
/// `a` holds, not `a`; that and every other computed name has a box by the row,
/// the vendor's answer here. The page names fields as `"foo"`, `"time-in-ms"` and
/// `"foo[3]"`, and says nothing of backticks: a name in backticks is the
/// vendor's, as it is of every function that takes a field
/// ([`super::plain_name`]).
pub open spec fn get_field_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    match argument(args, "source"@) {
        Some(arg) => match arg.is {
            Given::Expr(x) => match x.is {
                Kind::Text(s) => if ticked(s@) {
                    None
                } else {
                    Some(field(q, s@))
                },
                _ => None,
            },
            _ => None,
        },
        None => None,
    }
}

/// `beta:param()`: a parameter's value, which "is given when the query runs"
/// ([`parameter_said`]). Which parameter is one that the query writes: one that
/// a saved search's `?p` names is the vendor's.
pub open spec fn param_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    match written_of(args, "parameter"@) {
        Some(name) => Some(parameter_said(q.env, name)),
        None => None,
    }
}

/// `start()` and `end()` are the window of the run in milliseconds; no value
/// where the window has no such side. `now()` is when the query was issued.
pub open spec fn window_value(at: Option<int>) -> Value {
    match at {
        Some(t) => millis(Value::Time(t)),
        None => Value::Missing,
    }
}

// ---- Facts from the cases and the pages
/// "coalesce takes the first value that is not empty".
proof fn fact_coalesce_passes_over_the_empty_and_the_missing()
    ensures
        first_of(seq![Value::Str(seq!['1']), Value::Str(seq!['2'])], true) == Value::Str(seq!['1']),
        first_of(seq![Value::Missing, Value::Str(seq!['2'])], true) == Value::Str(seq!['2']),
        first_of(seq![Value::Str(Seq::empty()), Value::Str(seq!['2'])], true) == Value::Str(
            seq!['2'],
        ),
        first_of(seq![Value::Str(Seq::empty()), Value::Str(seq!['2'])], false) == Value::Str(
            Seq::empty(),
        ),
        first_of(seq![Value::Missing, Value::Missing], true) == Value::Missing,
{
    reveal_with_fuel(first_of, 3);
    let one_ = seq![Value::Str(seq!['1']), Value::Str(seq!['2'])];
    let gap = seq![Value::Missing, Value::Str(seq!['2'])];
    let blank = seq![Value::Str(Seq::empty()), Value::Str(seq!['2'])];
    let none = seq![Value::Missing, Value::Missing];
    assert(gap.skip(1) =~= seq![Value::Str(seq!['2'])]);
    assert(blank.skip(1) =~= seq![Value::Str(seq!['2'])]);
    assert(none.skip(1) =~= seq![Value::Missing]);
    assert(none.skip(1).skip(1) =~= Seq::<Value>::empty());
    assert(seq!['2'].len() == 1);
}

/// "concat": both, one missing, one empty, neither.
proof fn fact_concat_leaves_out_the_missing()
    ensures
        concat_of(seq![Value::Str(seq!['1']), Value::Str(seq!['2'])]) == Value::Str(seq!['1', '2']),
        concat_of(seq![Value::Missing, Value::Str(seq!['2'])]) == Value::Str(seq!['2']),
        concat_of(seq![Value::Str(Seq::empty()), Value::Str(seq!['2'])]) == Value::Str(seq!['2']),
        concat_of(seq![Value::Missing, Value::Missing]) == Value::Missing,
{
    reveal_with_fuel(texts_of, 3);
    reveal_with_fuel(joined, 3);
    let both = seq![Value::Str(seq!['1']), Value::Str(seq!['2'])];
    let gap = seq![Value::Missing, Value::Str(seq!['2'])];
    let blank = seq![Value::Str(Seq::empty()), Value::Str(seq!['2'])];
    let none = seq![Value::Missing, Value::Missing];
    assert(both.skip(1) =~= seq![Value::Str(seq!['2'])]);
    assert(both.skip(1).skip(1) =~= Seq::<Value>::empty());
    assert(texts_of(both) =~= seq![seq!['1'], seq!['2']]);
    assert(texts_of(both).drop_last() =~= seq![seq!['1']]);
    assert(joined(texts_of(both), Seq::empty()) =~= seq!['1', '2']);
    assert(gap.skip(1) =~= seq![Value::Str(seq!['2'])]);
    assert(gap.skip(1).skip(1) =~= Seq::<Value>::empty());
    assert(texts_of(gap) =~= seq![seq!['2']]);
    assert(blank.skip(1) =~= seq![Value::Str(seq!['2'])]);
    assert(blank.skip(1).skip(1) =~= Seq::<Value>::empty());
    assert(texts_of(blank) =~= seq![Seq::empty(), seq!['2']]);
    assert(texts_of(blank).drop_last() =~= seq![Seq::empty()]);
    assert(joined(texts_of(blank), Seq::empty()) =~= seq!['2']);
    assert(none.skip(1) =~= seq![Value::Missing]);
    assert(none.skip(1).skip(1) =~= Seq::<Value>::empty());
    assert(texts_of(none) =~= Seq::<Text>::empty());
}

/// Two texts with another between them.
proof fn fact_two_texts_joined(a: Text, b: Text, between: Text)
    ensures
        joined(seq![a, b], between) == a + between + b,
{
    reveal_with_fuel(joined, 3);
    assert(seq![a, b].drop_last() =~= seq![a]);
    assert(seq![a].drop_last() =~= Seq::<Text>::empty());
}

/// "concatArray stops at a gap": `<1|2>` of `1`, `2`, and `4` after a gap.
#[verifier::spinoff_prover]
proof fn fact_concat_array_wraps_the_run(values: Seq<Value>)
    requires
        values == seq![Value::Str(seq!['1']), Value::Str(seq!['2'])],
    ensures
        concat_array_of(values, seq!['<'], seq!['|'], seq!['>']) == Value::Str(
            seq!['<', '1', '|', '2', '>'],
        ),
        concat_array_of(Seq::empty(), seq!['<'], seq!['|'], seq!['>']) == Value::Missing,
{
    let texts = values.map_values(|v: Value| text_or_empty(v));
    assert(texts =~= seq![seq!['1'], seq!['2']]);
    fact_two_texts_joined(seq!['1'], seq!['2'], seq!['|']);
    assert(joined(texts, seq!['|']) == seq!['1'] + seq!['|'] + seq!['2']);
    assert(seq!['<'] + joined(texts, seq!['|']) + seq!['>'] =~= seq!['<', '1', '|', '2', '>']);
}

/// "array:length stops at a gap": one element where the second is missing.
proof fn fact_a_run_ends_at_a_gap(q: Asked)
    requires
        !q.cols.lists.contains(list_column(seq!['x'])),
        there(field(q, element_field(seq!['x'], 0))),
        !there(field(q, element_field(seq!['x'], 1))),
    ensures
        run_from(q, seq!['x'], 0, last_index(q, seq!['x'])).len() == 1,
{
    reveal_with_fuel(run_from, 3);
}

/// "a part of a split string": the last of `a/b/c`, `c/d` split at `/`, and none
/// past an end.
proof fn fact_a_part_is_counted_from_the_end()
    ensures
        part_at(seq![seq!['a'], seq!['b'], seq!['c']], -1) == Value::Str(seq!['c']),
        part_at(seq![seq!['c'], seq!['d']], -1) == Value::Str(seq!['d']),
        part_at(seq![seq!['c'], seq!['d']], 2) == Value::Missing,
        part_at(seq![seq!['c'], seq!['d']], -3) == Value::Missing,
{
}

/// "a part of a split string": the last of the parts of `c/d`, and all of them
/// where no `index` is given; a text that ends in a match is the vendor's.
proof fn fact_the_parts_of_a_split()
    ensures
        split_of(seq![seq!['c'], seq!['d']], Some(-1)) == Some(Value::Str(seq!['d'])),
        split_of(seq![seq!['c'], seq!['d']], None) == Some(
            Value::List(seq![Value::Str(seq!['c']), Value::Str(seq!['d'])]),
        ),
        split_of(seq![seq!['c'], Seq::empty()], Some(0)) is None,
{
    let parts = seq![seq!['c'], seq!['d']];
    assert(parts.map_values(|part: Text| Value::Str(part)) =~= seq![
        Value::Str(seq!['c']),
        Value::Str(seq!['d']),
    ]);
}

/// "a part of a split string": `/` cuts `c/d` in two.
proof fn fact_a_match_splits()
    ensures
        segments(
            seq!['c', '/', 'd'],
            seq![Match { start: 1, end: 2, groups: Seq::empty(), names: Seq::empty() }],
            0,
        ) == seq![seq!['c'], seq!['d']],
{
    reveal_with_fuel(segments, 2);
    let found = seq![Match { start: 1, end: 2, groups: Seq::empty(), names: Seq::empty() }];
    let s = seq!['c', '/', 'd'];
    assert(found.skip(1) =~= Seq::<Match>::empty());
    assert(s.subrange(0, 1) =~= seq!['c']);
    assert(s.skip(2) =~= seq!['d']);
    assert(segments(s, found, 0) =~= seq![seq!['c'], seq!['d']]);
}

/// "concat of a text that is no path is the vendor's": `in.a`, `x.k[0]` and
/// `@e[0]` are paths; `/`, `a/b`, ` at `, `a[]`, `1a` and nothing are not.
proof fn fact_a_path_names_a_field()
    ensures
        field_path(seq!['i', 'n', '.', 'a']),
        field_path(seq!['x', '.', 'k', '[', '0', ']']),
        field_path(seq!['@', 'e', '[', '1', '2', ']']),
        !field_path(seq!['/']),
        !field_path(seq!['a', '/', 'b']),
        !field_path(seq![' ', 'a', 't', ' ']),
        !field_path(seq!['a', '[', ']']),
        !field_path(seq!['1', 'a']),
        !field_path(seq!['a', '.']),
        !field_path(Seq::empty()),
{
    reveal(field_path);
    reveal_with_fuel(path_from, 8);
}

/// "a parameter twice is the vendor's": `field=a, field=b` is no list.
proof fn fact_a_parameter_twice_is_no_list(a: Arg, b: Arg)
    ensures
        !takes("crypto:md5"@, seq![("field"@, a), ("field"@, b)]),
{
    let args = seq![("field"@, a), ("field"@, b)];
    assert(args[0].0 == args[1].0);
}

/// "getField": a bare name is not the name of the column, so the call is the
/// vendor's.
proof fn fact_a_bare_name_is_computed(q: Asked, args: Seq<(Text, Arg)>, name: Expr)
    requires
        argument(args, "source"@) matches Some(arg) && arg.is == Given::Expr(name),
        name.is is Name,
    ensures
        get_field_given(q, args) is None,
{
}

/// "a filter on a field made by a function": a text a function makes is not
/// one the query writes, and a number one computes is a number.
proof fn fact_only_a_number_is_known_beforehand(q: Asked, call: Call)
    ensures
        call.name@ == "concat"@ ==> call_kind(q, call) == Ty::Any,
        call.name@ == "length"@ ==> call_kind(q, call) == Ty::Num,
        call.name@ == "math:mod"@ ==> call_kind(q, call) == Ty::Num,
{
    reveal_strlit("concat");
    reveal_strlit("length");
    reveal_strlit("math:mod");
    reveal_strlit("math:");
    reveal_strlit("text:length");
    reveal_strlit("round");
    reveal_strlit("parseInt");
    reveal_strlit("now");
    reveal_strlit("end");
    reveal_strlit("start");
    reveal_strlit("hash");
    reveal_strlit("duration");
    reveal_strlit("array:length");
    reveal_strlit("shannonEntropy");
    reveal_strlit("text:positionOf");
    reveal_strlit("text:editDistance");
    reveal_strlit("parseTimestamp");
    reveal_strlit("geography:distance");
    assert("math:mod"@.take(5) =~= "math:"@);
    if call.name@ == "concat"@ {
        assert(call.name@.take(5)[0] == 'c');
    }
}

/// "if chooses by a test": `then` where the condition holds, else `else`.
proof fn fact_if_chooses(q: Asked, args: Seq<(Text, Arg)>)
    requires
        argument(args, "condition"@) is Some,
        argument(args, "then"@) is Some,
        argument(args, "else"@) is Some,
        of_arg(q, args, "then"@, 0) == Value::Str(seq!['b', 'i', 'g']),
        of_arg(q, args, "else"@, 0) == Value::Str(seq!['s', 'm', 'a', 'l', 'l']),
    ensures
        truth_of(q, args, "condition"@, 0) ==> if_given(q, args, 0) == Some(
            Value::Str(seq!['b', 'i', 'g']),
        ),
        !truth_of(q, args, "condition"@, 0) ==> if_given(q, args, 0) == Some(
            Value::Str(seq!['s', 'm', 'a', 'l', 'l']),
        ),
{
}

/// "the run's time is milliseconds, and without a rule there is no start or
/// end".
proof fn fact_the_run_is_in_milliseconds()
    ensures
        millis(Value::Time(1767312000000_000000)) == Value::Int(1767312000000),
        window_value(None) == Value::Missing,
{
    reveal(opentide_semantics::number::down);
    assert(1767312000000_000000int / 1_000_000int == 1767312000000int) by (nonlinear_arith);
}

/// "getField": the column the literal names.
proof fn fact_get_field_reads_the_column(q: Asked, args: Seq<(Text, Arg)>, name: Expr)
    requires
        argument(args, "source"@) matches Some(arg) && arg.is == Given::Expr(name),
        name.is matches Kind::Text(s) && s@ == seq!['a'],
    ensures
        get_field_given(q, args) == Some(field(q, seq!['a'])),
{
}

/// "beta:param": the value the run is given.
proof fn fact_a_parameter_is_the_runs(q: Asked, args: Seq<(Text, Arg)>)
    requires
        written_of(args, "parameter"@) is Some,
    ensures
        param_given(q, args) == Some(parameter_said(q.env, written_of(args, "parameter"@)->0)),
{
}

} // verus!
