//! What an EQL expression is worth, and how a value is matched: the profile's
//! answers (`data/catalogs/eql/mir/`) and what Elasticsearch 9.5.6 answered, as
//! definitions over `opentide_eql::reading`'s plain tree.
//!
//! Elasticsearch asks the index where a field is compared with a literal, and a
//! script everywhere else. The two match letters and patterns their own ways.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::conditions::meets;
#[cfg(verus_keep_ghost)]
use super::{Asked, kind, open_name, read_as, unread, value_of};
#[cfg(verus_keep_ghost)]
use crate::eql::value::{is_above_nought, is_nought};
#[cfg(verus_keep_ghost)]
use crate::esql::value::Ty;
#[cfg(verus_keep_ghost)]
use crate::glob::{self, Part as Shape};
#[cfg(verus_keep_ghost)]
use crate::indexed::{Written, in_one_of, itself, some_value};
#[cfg(verus_keep_ghost)]
use crate::told::{self, one_meets, says_so, second, there};
#[cfg(verus_keep_ghost)]
use crate::unread::mir_reads;
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{Calc, Expr, How, Says, Sign};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{all_texts, between, group_text, length};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{as_text, shortest_digits, shortest_point, zeros};
#[cfg(verus_keep_ghost)]
use opentide_semantics::lucene::read_lucene;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Op;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{
    Operation, arithmetic, divide, int_value, is_finite, modulo, nearest, number, rounded,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::{Chars, Part as Class, Tree, all_matches};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with, said};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    Asks, contains, digits_value, ends, find, fits, fold, int_text, joined, leading, read_number,
    regex_matches, starts,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::{Mapping, one_to_one, unicode_lower};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Text, Value, key, keys, listed, one, scaled, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Dialect, Elements, Half, Quotient, TextUnit, Whole};
use vstd::prelude::*;

verus! {

// Literals -------------------------------------------------------------------
/// The other sign of a double, also of zero.
pub open spec fn flipped(bits: u64) -> u64 {
    if bits >= 0x8000_0000_0000_0000 {
        (bits - 0x8000_0000_0000_0000) as u64
    } else {
        (bits + 0x8000_0000_0000_0000) as u64
    }
}

/// A double as Java writes it, which is the text a keyword field is asked for:
/// `k == 7.50` finds `7.5`, `k == 1e1` finds `10.0`, `k == 1e7` finds `1.0E7`.
pub open spec fn java_text(bits: u64) -> Text {
    let digits = shortest_digits(bits);
    let point = shortest_point(bits);
    let many = digits.len() as int;
    let size = if point < -2 || point > 7 {
        digits.take(1) + "."@ + (if many > 1 {
            digits.skip(1)
        } else {
            "0"@
        }) + "E"@ + int_text(point - 1)
    } else if point <= 0 {
        "0."@ + zeros(-point) + digits
    } else if point >= many {
        digits + zeros(point - many) + ".0"@
    } else {
        digits.take(point) + "."@ + digits.skip(point)
    };
    if bits >= 0x8000_0000_0000_0000 {
        "-"@ + size
    } else {
        size
    }
}

/// A double as a literal.
pub open spec fn real_literal(bits: u64) -> Written {
    Written::Real(bits, java_text(bits))
}

/// The number a query writes without a sign: digits alone are a whole number of
/// 64 bits, and anything else is the nearest double. None where neither holds
/// it: Elasticsearch reads such a number its own way (`k ==
/// 9223372036854775808` finds that text, `k == 18446744073709551616` finds
/// `1.8446744073709552E19`), and it is a box.
pub open spec fn number_written(text: Text) -> Option<Written> {
    if leading(text) == text.len() {
        if 0 < text.len() && fits(digits_value(text) as int) {
            Some(Written::Int(digits_value(text) as int))
        } else {
            None
        }
    } else {
        match read_number(text) {
            Some(Value::Real(bits)) if is_finite(bits) => Some(real_literal(bits)),
            _ => None,
        }
    }
}

/// A sign before a number: `k == -0` asks for `0`, `k == -0.0` for `-0.0`.
pub open spec fn signed(minus: bool, of: Option<Written>) -> Option<Written> {
    match of {
        Some(Written::Int(n)) => Some(
            Written::Int(
                if minus {
                    -n
                } else {
                    n
                },
            ),
        ),
        Some(Written::Real(bits, text)) => Some(
            if minus {
                real_literal(flipped(bits))
            } else {
                Written::Real(bits, text)
            },
        ),
        _ => None,
    }
}

/// The literal an expression is, a sign before a number being part of it; None
/// for any other.
pub open spec fn literal_in(of: Expr) -> Option<Written>
    decreases of,
{
    match of.says {
        Says::Null => Some(Written::Null),
        Says::Bool(is) => Some(Written::Bool(is)),
        Says::Text(text) => Some(Written::Text(text@)),
        Says::Number(text) => number_written(text@),
        Says::Signed { minus, of } => signed(minus, literal_in(*of)),
        _ => None,
    }
}

// Fields ---------------------------------------------------------------------
/// Whether an expression names a field anywhere (also one without a name).
pub open spec fn names_a_field(of: Expr) -> bool
    decreases of,
{
    match of.says {
        Says::Field { .. } | Says::Unnamed(_) => true,
        Says::And(all) | Says::Or(all) => some_names(all@),
        Says::Not(x) => names_a_field(*x),
        Says::Compare(a, _, b) => names_a_field(*a) || names_a_field(*b),
        Says::Among { of: x, values, .. } => names_a_field(*x) || some_names(values@),
        Says::Signed { of: x, .. } => names_a_field(*x),
        Says::Math(first, rest) => names_a_field(*first) || run_names(rest@),
        Says::Call { args, .. } => some_names(args@),
        Says::Lineage { of: Some(events), .. } => match events.condition {
            Some(condition) => names_a_field(condition),
            None => false,
        },
        _ => false,
    }
}

/// Whether one of some expressions does.
pub open spec fn some_names(of: Seq<Expr>) -> bool
    decreases of,
{
    if of.len() == 0 {
        false
    } else {
        some_names(of.drop_last()) || names_a_field(of.last())
    }
}

/// Whether an operand of a run does.
pub open spec fn run_names(of: Seq<(Calc, Expr)>) -> bool
    decreases of,
{
    if of.len() == 0 {
        false
    } else {
        run_names(of.drop_last()) || names_a_field(of.last().1)
    }
}

/// Whether it is a field, also one without a name.
pub open spec fn is_field(of: Expr) -> bool {
    of.says is Field || of.says is Unnamed
}

/// Whether a run is too long to be read: "32 operators or more".
pub open spec fn too_long(rest: Seq<(Calc, Expr)>) -> bool {
    rest.len() >= 32
}

/// The fields a script reads for it, in the order written, each as often as it
/// is written, and whether each is optional. What stands inside a part that is
/// `unread` is not read. A field without a name is such a part: Elasticsearch
/// refuses it.
pub open spec fn reads(of: Expr) -> Seq<(Text, bool)>
    decreases of,
{
    match of.says {
        Says::Field { name, optional } => seq![(name@, optional)],
        Says::Signed { of: x, .. } => reads(*x),
        Says::Math(first, rest) => if too_long(rest@) {
            Seq::empty()
        } else {
            reads(*first) + run_reads(rest@)
        },
        Says::Call { args, .. } => all_reads(args@),
        _ => Seq::empty(),
    }
}

/// The fields of some arguments, one after the other.
pub open spec fn all_reads(of: Seq<Expr>) -> Seq<(Text, bool)>
    decreases of,
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        all_reads(of.drop_last()) + reads(of.last())
    }
}

/// The fields of the operands of a run.
pub open spec fn run_reads(of: Seq<(Calc, Expr)>) -> Seq<(Text, bool)>
    decreases of,
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        run_reads(of.drop_last()) + reads(of.last().1)
    }
}

/// Whether picks are one value each of the fields read: a value of the field, and
/// `null` where it has none. "A missing optional place reads as a default", so a
/// script runs also where a field has no value.
pub open spec fn are_picks(q: Asked, fields: Seq<(Text, bool)>, picks: Seq<Value>) -> bool {
    &&& picks.len() == fields.len()
    &&& forall|i: int|
        0 <= i < fields.len() ==> picked(value_of(q, fields[i].0), #[trigger] picks[i])
}

/// The same of one field.
pub open spec fn picked(field: Value, pick: Value) -> bool {
    some_value(field, is_value(pick)) || !there(field) && pick is Missing
}

/// To be a value.
pub open spec fn is_value(of: Value) -> spec_fn(Value) -> bool {
    |one: Value| one == of
}

// Types ----------------------------------------------------------------------
/// Whether a type is one of whole numbers.
pub open spec fn is_whole(ty: Ty) -> bool {
    ty is Int || ty is Long
}

/// What two numbers give: a `double` beside a `double`.
pub open spec fn numeric(a: Ty, b: Ty) -> Ty {
    if a is Double || b is Double {
        Ty::Double
    } else if is_whole(a) && is_whole(b) {
        Ty::Long
    } else {
        Ty::Unknown
    }
}

/// Whether a function is one of arithmetic, and which.
pub open spec fn calc_of(name: Text) -> Option<Calc> {
    if name == "add"@ {
        Some(Calc::Add)
    } else if name == "subtract"@ {
        Some(Calc::Subtract)
    } else if name == "multiply"@ {
        Some(Calc::Multiply)
    } else if name == "divide"@ {
        Some(Calc::Divide)
    } else if name == "modulo"@ {
        Some(Calc::Modulo)
    } else {
        None
    }
}

/// The type a value has as far as it is known.
pub open spec fn type_in(q: Asked, of: Expr) -> Ty
    decreases of,
{
    match of.says {
        Says::Null => Ty::Null,
        Says::Bool(_) => Ty::Bool,
        Says::Text(_) => Ty::Text,
        Says::Number(text) => match number_written(text@) {
            Some(Written::Int(_)) => Ty::Long,
            Some(_) => Ty::Double,
            None => Ty::Unknown,
        },
        Says::Field { name, .. } => kind(read_as(q.renamed, name@), q.ecs),
        Says::Signed { of: x, .. } => type_in(q, *x),
        Says::Math(first, rest) => if too_long(rest@) {
            Ty::Unknown
        } else {
            run_type(type_in(q, *first), run_types(q, rest@))
        },
        Says::Call { name, args, .. } => if name@ == "length"@ || name@ == "indexOf"@ {
            Ty::Long
        } else if name@ == "concat"@ || name@ == "string"@ || name@ == "substring"@ || name@
            == "between"@ {
            Ty::Text
        } else if name@ == "number"@ {
            Ty::Double
        } else if calc_of(name@) is Some && args@.len() == 2 {
            numeric(type_in(q, args@[0]), type_in(q, args@[1]))
        } else if name@ == "add"@ || name@ == "subtract"@ || name@ == "multiply"@ {
            Ty::Long
        } else {
            Ty::Unknown
        },
        // A condition in the place of a value is read as a part that is not.
        _ => Ty::Unknown,
    }
}

/// The types of the operands of a run.
pub open spec fn run_types(q: Asked, of: Seq<(Calc, Expr)>) -> Seq<Ty>
    decreases of,
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        run_types(q, of.drop_last()).push(type_in(q, of.last().1))
    }
}

/// The type of a run, from the left.
pub open spec fn run_type(first: Ty, rest: Seq<Ty>) -> Ty
    decreases rest.len(),
{
    if rest.len() == 0 {
        first
    } else {
        numeric(run_type(first, rest.drop_last()), rest.last())
    }
}

// Arithmetic -----------------------------------------------------------------
/// Whether the query writes the divisor, and not as a zero.
pub open spec fn divides_by_a_literal(divisor: Expr) -> bool {
    match literal_in(divisor) {
        Some(Written::Int(n)) => n != 0,
        Some(Written::Real(bits, _)) => bits != 0 && bits != 0x8000_0000_0000_0000,
        Some(_) => true,
        None => false,
    }
}

/// "Two whole numbers divide to a whole number, cut toward zero", and any
/// others to a real one. Where a type is not known, which it is stays open.
pub open spec fn quotient(q: Asked, a: Ty, b: Ty) -> Quotient {
    if a is Double || b is Double {
        Quotient::Real
    } else if is_whole(a) && is_whole(b) {
        Quotient::Truncate
    } else if second(q.env, open_name("whole_numbers"@)) {
        Quotient::Real
    } else {
        Quotient::Truncate
    }
}

// The sign of zero: "what a script computes may be minus zero too", as Java
// computes it. The module's arithmetic has one zero.
/// Whether a number has a minus sign before it, also a zero.
pub open spec fn is_below(v: Value) -> bool {
    match number(v) {
        Some(Value::Int(n)) => n < 0,
        Some(Value::Real(bits)) => bits >= 0x8000_0000_0000_0000,
        _ => false,
    }
}

/// A double of 0 with the sign it has: `-1.5 * 0` is `-0.0`.
pub open spec fn zero_signed(of: Value, minus: bool) -> Value {
    if minus && of == Value::Real(0u64) {
        Value::Real(0x8000_0000_0000_0000u64)
    } else {
        of
    }
}

/// One operator with its two operands, their types, and the expression on its
/// right.
pub open spec fn calculated(
    q: Asked,
    op: Calc,
    a: Value,
    b: Value,
    left: Ty,
    right: Ty,
    divisor: Expr,
) -> Value {
    if (op is Divide || op is Modulo) && !divides_by_a_literal(divisor) {
        // "By zero the query fails", so what another divisor gives is
        // Elasticsearch's to say, also beside a missing value.
        told::answer(
            q.env,
            if op is Divide {
                "divide"@
            } else {
                "modulo"@
            },
            seq![a, b],
        )
    } else if a is Missing || b is Missing {
        // "A function of a missing value gives null."
        Value::Missing
    } else {
        match op {
            Calc::Add => zero_signed(arithmetic(Operation::Add, a, b), is_below(a) && is_below(b)),
            Calc::Subtract => zero_signed(
                arithmetic(Operation::Subtract, a, b),
                is_below(a) && !is_below(b),
            ),
            Calc::Multiply => zero_signed(
                arithmetic(Operation::Multiply, a, b),
                is_below(a) != is_below(b),
            ),
            Calc::Divide => zero_signed(
                divide(a, b, quotient(q, left, right)),
                is_below(a) != is_below(b),
            ),
            // "With the sign of the dividend."
            Calc::Modulo => zero_signed(modulo(a, b, Whole::Truncate), is_below(a)),
        }
    }
}

/// A run "from the left": the first operand, and then each operator.
pub open spec fn run_from(
    q: Asked,
    first: Value,
    ty: Ty,
    rest: Seq<(Calc, Expr)>,
    values: Seq<Value>,
    n: nat,
) -> Value
    decreases n,
{
    if n == 0 || n > rest.len() || n > values.len() {
        first
    } else {
        let before = (n - 1) as nat;
        calculated(
            q,
            rest[before as int].0,
            run_from(q, first, ty, rest, values, before),
            values[before as int],
            run_type(ty, run_types(q, rest.take(before as int))),
            type_in(q, rest[before as int].1),
            rest[before as int].1,
        )
    }
}

/// A sign `-` before a value: a double changes its sign, also zero.
pub open spec fn negated(v: Value) -> Value {
    match number(v) {
        Some(Value::Int(n)) => int_value(-n),
        Some(Value::Real(bits)) => Value::Real(flipped(bits)),
        _ => Value::Missing,
    }
}

// Texts ----------------------------------------------------------------------
/// The name a box has for a function: `~` tells the two apart.
pub open spec fn boxed_name(name: Text, folded: bool) -> Text {
    if folded {
        name + "~"@
    } else {
        name
    }
}

/// Whether the module writes a value of a type as a text itself. It does not
/// write a `double` or a date, "which it writes in Java's form".
pub open spec fn writes(ty: Ty) -> bool {
    ty is Text || ty is Null || ty is Int || ty is Long || ty is Bool || ty is Ip || ty is Unknown
}

/// Whether a value is written as IPv6 and may be an IPv4 address, which
/// Elasticsearch writes as that: `::ffff:10.0.0.1` is `10.0.0.1`.
pub open spec fn written_as_ipv6(v: Value) -> bool {
    as_text(v) matches Some(s) && starts(s, "::ffff:"@)
}

/// How `string` writes one value of such a type. A text is itself. Elasticsearch
/// says how such an address is written, and where the type is not known also a
/// real number and a time. A list is neither of these two, also a list of one
/// that a function made: `type_of` calls it a `list`, and no field reads as one.
pub open spec fn string_of(q: Asked, ty: Ty, v: Value) -> Value {
    if ty is Text || ty is Null {
        v
    } else if ty is Ip && written_as_ipv6(v) || ty is Unknown && (v is Real || v is Time
        || written_as_ipv6(v)) {
        told::answer(q.env, "string"@, seq![v])
    } else {
        match as_text(v) {
            Some(s) => Value::Str(s),
            None => Value::Missing,
        }
    }
}

/// The same of each argument.
pub open spec fn strings_of(q: Asked, args: Seq<Expr>, given: Seq<Value>) -> Seq<Value> {
    Seq::new(given.len(), |i: int| string_of(q, type_in(q, args[i]), given[i]))
}

/// `concat` and `string`: each argument as a text, one after the other; "null
/// where an argument is". `concat()` is the empty text. A box beside a type the
/// module does not write.
pub open spec fn texts_joined(
    q: Asked,
    name: Text,
    folded: bool,
    args: Seq<Expr>,
    given: Seq<Value>,
) -> Value {
    let other = told::answer(q.env, boxed_name(name, folded), given);
    if name == "string"@ {
        if writes(type_in(q, args[0])) {
            string_of(q, type_in(q, args[0]), given[0])
        } else {
            other
        }
    } else if args.len() == 0 {
        Value::Str(Seq::empty())
    } else if forall|i: int| 0 <= i < args.len() ==> writes(#[trigger] type_in(q, args[i])) {
        match all_texts(strings_of(q, args, given)) {
            Some(parts) => Value::Str(joined(parts, Seq::empty())),
            None => Value::Missing,
        }
    } else {
        other
    }
}

/// A place a query writes: a whole number. Elasticsearch keeps 32 bits of it.
pub open spec fn place_in(of: Expr) -> Option<int> {
    match literal_in(of) {
        Some(Written::Int(n)) if -0x8000_0000 <= n <= 0x7fff_ffff => Some(n),
        _ => None,
    }
}

/// A text a query writes that is not empty.
pub open spec fn text_in(of: Expr) -> Option<Text> {
    match literal_in(of) {
        Some(Written::Text(text)) if text.len() > 0 => Some(text),
        _ => None,
    }
}

/// How many UTF-16 units stand before the character at a place.
pub open spec fn units(s: Text, at: int) -> int {
    length(s.take(at), TextUnit::Utf16) as int
}

/// A place counted from the end where it is negative, and at least 0.
pub open spec fn from_end(at: int, len: int) -> int {
    if at >= 0 {
        at
    } else if len + at < 0 {
        0
    } else {
        len + at
    }
}

/// The UTF-16 units of a text, and 0 where it has no length.
pub open spec fn counted(s: Text) -> int {
    if fits(length(s, TextUnit::Utf16) as int) {
        length(s, TextUnit::Utf16) as int
    } else {
        0
    }
}

/// `substring` of a text: from a place to one that is not in it, in UTF-16
/// units; "a negative place counts from the end". What is past the end is nothing.
/// A text with a character of two UTF-16 units is a box (see astral).
///
/// A text of Elasticsearch is a Java string, whose length an `i32` holds. Here a
/// text is any sequence: one too long for an `i64` has no length, as `length`
/// says of it, and a place counted from its end is one counted from 0.
pub open spec fn sliced(s: Text, start: int, stop: Option<int>) -> Text {
    let len = counted(s);
    let from = from_end(start, len);
    let to = match stop {
        None => len,
        Some(stop) => from_end(stop, len),
    };
    if from >= to {
        Seq::empty()
    } else {
        between(s, TextUnit::Utf16, from, to)
    }
}

/// [`sliced`] as a value. The rest of a text from a place on is missing where
/// the text has no length to run to.
pub open spec fn slice_value(s: Text, start: int, stop: Option<int>) -> Value {
    if start >= 0 && stop is None && !fits(length(s, TextUnit::Utf16) as int) {
        Value::Missing
    } else {
        Value::Str(sliced(s, start, stop))
    }
}

/// How many units a text takes as a value, and nothing of what is no text.
pub open spec fn text_units(v: Value, unit: TextUnit) -> Value {
    match as_text(v) {
        Some(s) => int_value(length(s, unit) as int),
        None => Value::Missing,
    }
}

/// Whether a text has a character that takes two UTF-16 units, as a test of its
/// length in those units against its length in characters finds it. Elasticsearch
/// keeps the half of such a character that a place cuts through (Java), which no
/// text here can hold: what is cut from such a text is for Elasticsearch to say.
/// (`length(substring(s, 1, 2)) == 1` finds `a😀b`, `substring(s, 0, 2) == "a"`
/// finds none, measured.)
pub open spec fn astral(q: Asked, v: Value) -> bool {
    one_meets(
        q.env,
        q.own,
        Op::Gt,
        Case::Exact,
        text_units(v, TextUnit::Utf16),
        seq![text_units(v, TextUnit::Char)],
    )
}

/// `substring`. A box where a place is not written as a whole number: "a
/// missing place reads as a default", which is Elasticsearch's to apply.
pub open spec fn substring_of(q: Asked, folded: bool, args: Seq<Expr>, given: Seq<Value>) -> Value {
    let other = told::answer(q.env, boxed_name("substring"@, folded), given);
    let start = place_in(args[1]);
    let ends = args.len() == 3;
    let stop = if ends {
        place_in(args[2])
    } else {
        None
    };
    if start is None || ends && stop is None {
        other
    } else {
        match as_text(given[0]) {
            Some(s) => if astral(q, given[0]) {
                other
            } else {
                slice_value(s, start->0, stop)
            },
            None => Value::Missing,
        }
    }
}

/// A text as a function compares it: with `~`, in lower case, every letter of
/// it, as Java writes lower case.
pub open spec fn lowered_where(folded: bool, s: Text) -> Text {
    if folded {
        unicode_lower(s, true)
    } else {
        s
    }
}

/// The first place from a character on where a text occurs, at `start` UTF-16
/// units or later, in those units.
pub open spec fn first_at(s: Text, v: Text, start: int, k: nat) -> Value
    decreases s.len() + 1 - k,
{
    if k > s.len() {
        Value::Missing
    } else if starts(s.skip(k as int), v) && units(s, k as int) >= start {
        int_value(units(s, k as int))
    } else {
        first_at(s, v, start, k + 1)
    }
}

/// [`first_at`] from a place. A rest from a place is missing where the text has
/// no length, as in [`slice_value`], and nothing is found in it.
pub open spec fn placed_at(s: Text, v: Text, start: int) -> Value {
    if start > 0 && !fits(length(s, TextUnit::Utf16) as int) {
        Value::Missing
    } else {
        first_at(s, v, start, 0)
    }
}

/// `indexOf`: "null where it is not found"; a negative start is 0. A box "where
/// the text is empty or not written in the query", as is a start that is not
/// written.
pub open spec fn index_of(q: Asked, folded: bool, args: Seq<Expr>, given: Seq<Value>) -> Value {
    let other = told::answer(q.env, boxed_name("indexOf"@, folded), given);
    let start = if args.len() == 3 {
        place_in(args[2])
    } else {
        Some(0int)
    };
    match (text_in(args[1]), start) {
        (Some(part), Some(start)) => match as_text(given[0]) {
            Some(s) => placed_at(lowered_where(folded, s), lowered_where(folded, part), start),
            None => Value::Missing,
        },
        _ => other,
    }
}

/// The last place at or before a character where a text occurs.
pub open spec fn last_at(s: Text, v: Text, k: nat) -> Option<nat>
    decreases k,
{
    if starts(s.skip(k as int), v) {
        Some(k)
    } else if k == 0 {
        None
    } else {
        last_at(s, v, (k - 1) as nat)
    }
}

/// What stands between the first `left` of a text and the next `right`, or with
/// `greedy` the last; "empty where there is none". With `~` the places are
/// those in the lower case of the three, and the text is cut from the source,
/// by places [`counted`] in the lower case.
pub open spec fn found_between(
    s: Text,
    left: Text,
    right: Text,
    greedy: bool,
    folded: bool,
) -> Text {
    let all = lowered_where(folded, s);
    let (l, r) = (lowered_where(folded, left), lowered_where(folded, right));
    match find(all, l, 0) {
        None => Seq::empty(),
        Some(at) => {
            let start = at + l.len();
            let stop = if greedy {
                last_at(all, r, all.len())
            } else {
                find(all, r, start)
            };
            match stop {
                Some(stop) if stop >= start => if folded {
                    let from = counted(all.take(start as int));
                    between(
                        s,
                        TextUnit::Utf16,
                        from,
                        from + counted(all.subrange(start as int, stop as int)),
                    )
                } else {
                    all.subrange(start as int, stop as int)
                },
                _ => Seq::empty(),
            }
        },
    }
}

/// `between`. A box "where a side is empty or not written in the query", as is
/// a `greedy` that is not `false`: a missing one fails the query, and `true` fails
/// it where the last right side stands before the end of the first left one
/// (`between(s, "a", "a", true)` of "ab", measured).
pub open spec fn between_of(q: Asked, folded: bool, args: Seq<Expr>, given: Seq<Value>) -> Value {
    let other = told::answer(q.env, boxed_name("between"@, folded), given);
    let greedy = if args.len() == 4 {
        match literal_in(args[3]) {
            Some(Written::Bool(false)) => Some(false),
            _ => None,
        }
    } else {
        Some(false)
    };
    match (text_in(args[1]), text_in(args[2]), greedy) {
        (Some(left), Some(right), Some(greedy)) => match as_text(given[0]) {
            Some(s) => Value::Str(found_between(s, left, right, greedy, folded)),
            None => Value::Missing,
        },
        _ => other,
    }
}

/// `length`: "in UTF-16 units".
pub open spec fn length_of(q: Asked, given: Seq<Value>) -> Value {
    if given[0] is Missing {
        Value::Missing
    } else {
        match as_text(given[0]) {
            Some(s) => int_value(length(s, TextUnit::Utf16) as int),
            // A list of several has no length.
            None => Value::Missing,
        }
    }
}

/// What a call gives as a value, for the values of its arguments. A function
/// that nobody computes (also `number`, and a test such as `startsWith` where
/// its answer is a value), a name nobody knows and a wrong count of arguments
/// are what Elasticsearch answers for those values.
pub open spec fn called(
    q: Asked,
    name: Text,
    folded: bool,
    args: Seq<Expr>,
    given: Seq<Value>,
) -> Value {
    let n = args.len();
    if name == "concat"@ || name == "string"@ && n == 1 {
        texts_joined(q, name, folded, args, given)
    } else if name == "length"@ && n == 1 && !folded {
        length_of(q, given)
    } else if name == "substring"@ && (n == 2 || n == 3) {
        substring_of(q, folded, args, given)
    } else if name == "indexOf"@ && (n == 2 || n == 3) {
        index_of(q, folded, args, given)
    } else if name == "between"@ && (n == 3 || n == 4) {
        between_of(q, folded, args, given)
    } else if calc_of(name) is Some && n == 2 {
        calculated(
            q,
            calc_of(name)->0,
            given[0],
            given[1],
            type_in(q, args[0]),
            type_in(q, args[1]),
            args[1],
        )
    } else {
        told::answer(q.env, boxed_name(name, folded), given)
    }
}

// What a script computes -----------------------------------------------------
// The module has one zero. So a script computes a value and, beside it, the
// sign that Java carries with it. It also has no answer for some picks: it does
// not run for them.
/// What one operator gives, as the module computes it.
pub open spec fn combined(
    q: Asked,
    op: Calc,
    a: Value,
    b: Value,
    left: Ty,
    right: Ty,
    divisor: Expr,
) -> Value {
    if (op is Divide || op is Modulo) && !divides_by_a_literal(divisor) {
        told::answer(
            q.env,
            if op is Divide {
                "divide"@
            } else {
                "modulo"@
            },
            seq![a, b],
        )
    } else {
        match op {
            Calc::Add => arithmetic(Operation::Add, a, b),
            Calc::Subtract => arithmetic(Operation::Subtract, a, b),
            Calc::Multiply => arithmetic(Operation::Multiply, a, b),
            Calc::Divide => divide(a, b, quotient(q, left, right)),
            Calc::Modulo => modulo(a, b, Whole::Truncate),
        }
    }
}

/// Whether the script names what a run has come to after `n` of its operators: a
/// run of more than 8 is named after every fourth one.
pub open spec fn named_after(len: nat, n: nat) -> bool {
    len > 8 && n % 4 == 0 && n < len
}

/// What a run has come to after `n` of its operators, "from the left", as the
/// module computes it. A name a script gives it stands for that very value.
pub open spec fn run_made(
    q: Asked,
    first: Value,
    ty: Ty,
    rest: Seq<(Calc, Expr)>,
    values: Seq<Value>,
    n: nat,
) -> Value
    decreases n,
{
    if n == 0 || n > rest.len() || n > values.len() {
        first
    } else {
        let before = (n - 1) as nat;
        combined(
            q,
            rest[before as int].0,
            run_made(q, first, ty, rest, values, before),
            values[before as int],
            run_type(ty, run_types(q, rest.take(before as int))),
            type_in(q, rest[before as int].1),
            rest[before as int].1,
        )
    }
}

/// The value the module computes, given one value for each of `reads(of)`, in
/// that order.
pub open spec fn worked(q: Asked, of: Expr, picks: Seq<Value>) -> Value
    decreases of,
{
    if literal_in(of) is Some {
        itself(literal_in(of)->0)
    } else {
        match of.says {
            Says::Field { .. } => picks[0],
            Says::Signed { minus, of: x } => if minus {
                arithmetic(Operation::Multiply, worked(q, *x, picks), Value::Int(-1))
            } else {
                worked(q, *x, picks)
            },
            Says::Math(first, rest) => if too_long(rest@) {
                unread(q, of.at)
            } else {
                let n = reads(*first).len() as int;
                run_made(
                    q,
                    worked(q, *first, picks.take(n)),
                    type_in(q, *first),
                    rest@,
                    worked_each(q, rest@, picks.skip(n)),
                    rest@.len(),
                )
            },
            Says::Call { name, folded, args } => {
                let given = all_worked(q, args@, picks);
                if calc_of(name@) is Some && args@.len() == 2 {
                    combined(
                        q,
                        calc_of(name@)->0,
                        given[0],
                        given[1],
                        type_in(q, args@[0]),
                        type_in(q, args@[1]),
                        args@[1],
                    )
                } else {
                    called(q, name@, folded, args@, given)
                }
            },
            // "An expression in the place of a value that is no value."
            _ => unread(q, of.at),
        }
    }
}

/// The values of some arguments, each from its own picks.
pub open spec fn all_worked(q: Asked, of: Seq<Expr>, picks: Seq<Value>) -> Seq<Value>
    decreases of,
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        let n = all_reads(of.drop_last()).len() as int;
        all_worked(q, of.drop_last(), picks.take(n)).push(worked(q, of.last(), picks.skip(n)))
    }
}

/// The same of the operands of a run.
pub open spec fn worked_each(q: Asked, of: Seq<(Calc, Expr)>, picks: Seq<Value>) -> Seq<Value>
    decreases of,
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        let n = run_reads(of.drop_last()).len() as int;
        worked_each(q, of.drop_last(), picks.take(n)).push(worked(q, of.last().1, picks.skip(n)))
    }
}

/// Whether a value is below 0, as a test of the module finds it.
pub open spec fn under_zero(q: Asked, v: Value) -> bool {
    one_meets(q.env, q.own, Op::Lt, Case::Exact, v, seq![Value::Int(0)])
}

/// Whether what has this type may be minus zero: not a whole number.
pub open spec fn may_be_signed(q: Asked, ty: Ty) -> bool {
    ty is Double || !is_whole(ty) && second(q.env, open_name("whole_numbers"@))
}

/// Whether a number the query writes is above 0.
pub open spec fn above(literal: Option<Written>) -> bool {
    literal matches Some(of) && is_above_nought(of)
}

/// Whether the query writes a number that is not below 0. A product or quotient of one
/// below 0 may be so small that it is minus zero: `-1e-300 * 1e-300 - x == -0.0` finds
/// `x` = 0 (measured).
pub open spec fn not_below(literal: Option<Written>) -> bool {
    literal matches Some(of) && (is_above_nought(of) || is_nought(of))
}

/// Whether an operator writes a sign, given whether its sides carry one and what
/// literals they are. "A number above 0 leaves the sign as it is": the sign of
/// the other side is kept, where it has one or is a number not below 0.
pub open spec fn may_write(
    op: Calc,
    a: bool,
    b: bool,
    left: Option<Written>,
    right: Option<Written>,
) -> bool {
    let by_above = above(right) && (a || not_below(left));
    match op {
        Calc::Multiply => if by_above {
            a
        } else if above(left) && (b || not_below(right)) {
            b
        } else {
            true
        },
        Calc::Divide => if by_above {
            a
        } else {
            true
        },
        Calc::Modulo => true,
        Calc::Add => a && b,
        Calc::Subtract => a,
    }
}

/// The same of what it gives: a whole number has no sign.
pub open spec fn may_after(
    op: Calc,
    a: bool,
    b: bool,
    left: Option<Written>,
    right: Option<Written>,
    ty: Ty,
) -> bool {
    !is_whole(ty) && may_write(op, a, b, left, right)
}

/// Whether a sign is carried beside the value: where it can be minus zero, which
/// a whole number and a field never are.
pub open spec fn may(q: Asked, of: Expr) -> bool
    decreases of,
{
    if literal_in(of) is Some {
        itself(literal_in(of)->0) == Value::Real(0x8000_0000_0000_0000u64)
    } else {
        match of.says {
            Says::Signed { minus, of: x } => if minus {
                !is_whole(type_in(q, *x))
            } else {
                may(q, *x)
            },
            Says::Math(first, rest) => !too_long(rest@) && run_may(
                q,
                may(q, *first),
                literal_in(*first),
                type_in(q, *first),
                rest@,
                may_each(q, rest@),
                rest@.len(),
            ),
            Says::Call { name, args, .. } => calc_of(name@) is Some && args@.len() == 2
                && may_after(
                calc_of(name@)->0,
                may_each_of(q, args@)[0],
                may_each_of(q, args@)[1],
                literal_in(args@[0]),
                literal_in(args@[1]),
                type_in(q, of),
            ),
            _ => false,
        }
    }
}

/// The same of each operand of a run.
pub open spec fn may_each(q: Asked, of: Seq<(Calc, Expr)>) -> Seq<bool>
    decreases of,
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        may_each(q, of.drop_last()).push(may(q, of.last().1))
    }
}

/// The same of each argument.
pub open spec fn may_each_of(q: Asked, of: Seq<Expr>) -> Seq<bool>
    decreases of,
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        may_each_of(q, of.drop_last()).push(may(q, of.last()))
    }
}

/// The same of a run after `n` of its operators.
pub open spec fn run_may(
    q: Asked,
    first: bool,
    literal: Option<Written>,
    ty: Ty,
    rest: Seq<(Calc, Expr)>,
    each: Seq<bool>,
    n: nat,
) -> bool
    decreases n,
{
    if n == 0 || n > rest.len() || n > each.len() {
        first
    } else {
        let before = (n - 1) as nat;
        may_after(
            rest[before as int].0,
            run_may(q, first, literal, ty, rest, each, before),
            each[before as int],
            if before == 0 {
                literal
            } else {
                None
            },
            literal_in(rest[before as int].1),
            run_type(ty, run_types(q, rest.take(n as int))),
        )
    }
}

/// The sign that is carried after an operator, by the signs of its sides and
/// what it has come to. "A product and a quotient are below 0 where one side is,
/// a remainder where the dividend is, and two minus zeros make one, as does one
/// without a zero." Where none is written, the value says whether it is below 0.
pub open spec fn minus_after(
    q: Asked,
    op: Calc,
    a: bool,
    b: bool,
    written: bool,
    ty: Ty,
    value: Value,
) -> bool {
    if !may_be_signed(q, ty) || !written {
        under_zero(q, value)
    } else {
        match op {
            Calc::Multiply | Calc::Divide => a != b,
            Calc::Modulo => a,
            Calc::Add => under_zero(q, value) || a && b,
            Calc::Subtract => under_zero(q, value) || a && !b,
        }
    }
}

/// Whether what a script computes has a minus sign as Java carries it, also a
/// zero.
pub open spec fn minus(q: Asked, of: Expr, picks: Seq<Value>) -> bool
    decreases of,
{
    if literal_in(of) is Some {
        match itself(literal_in(of)->0) {
            Value::Int(n) => n < 0,
            Value::Real(bits) => bits >= 0x8000_0000_0000_0000,
            v => under_zero(q, v),
        }
    } else {
        match of.says {
            Says::Signed { minus: turned, of: x } => if !turned {
                minus(q, *x, picks)
            } else if may_be_signed(q, type_in(q, *x)) {
                !minus(q, *x, picks)
            } else {
                under_zero(q, worked(q, of, picks))
            },
            Says::Math(first, rest) => if too_long(rest@) {
                under_zero(q, worked(q, of, picks))
            } else {
                let n = reads(*first).len() as int;
                run_minus(
                    q,
                    minus(q, *first, picks.take(n)),
                    worked(q, *first, picks.take(n)),
                    may(q, *first),
                    literal_in(*first),
                    type_in(q, *first),
                    rest@,
                    minus_each(q, rest@, picks.skip(n)),
                    worked_each(q, rest@, picks.skip(n)),
                    may_each(q, rest@),
                    rest@.len(),
                )
            },
            Says::Call { name, args, .. } => if calc_of(name@) is Some && args@.len() == 2 {
                minus_after(
                    q,
                    calc_of(name@)->0,
                    minus_each_of(q, args@, picks)[0],
                    minus_each_of(q, args@, picks)[1],
                    may_write(
                        calc_of(name@)->0,
                        may_each_of(q, args@)[0],
                        may_each_of(q, args@)[1],
                        literal_in(args@[0]),
                        literal_in(args@[1]),
                    ),
                    type_in(q, of),
                    worked(q, of, picks),
                )
            } else {
                under_zero(q, worked(q, of, picks))
            },
            _ => under_zero(q, worked(q, of, picks)),
        }
    }
}

/// The signs of the operands of a run.
pub open spec fn minus_each(q: Asked, of: Seq<(Calc, Expr)>, picks: Seq<Value>) -> Seq<bool>
    decreases of,
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        let n = run_reads(of.drop_last()).len() as int;
        minus_each(q, of.drop_last(), picks.take(n)).push(minus(q, of.last().1, picks.skip(n)))
    }
}

/// The signs of some arguments.
pub open spec fn minus_each_of(q: Asked, of: Seq<Expr>, picks: Seq<Value>) -> Seq<bool>
    decreases of,
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        let n = all_reads(of.drop_last()).len() as int;
        minus_each_of(q, of.drop_last(), picks.take(n)).push(minus(q, of.last(), picks.skip(n)))
    }
}

/// The sign of a run after `n` of its operators.
pub open spec fn run_minus(
    q: Asked,
    first: bool,
    value: Value,
    carried: bool,
    literal: Option<Written>,
    ty: Ty,
    rest: Seq<(Calc, Expr)>,
    signs: Seq<bool>,
    values: Seq<Value>,
    carries: Seq<bool>,
    n: nat,
) -> bool
    decreases n,
{
    if n == 0 || n > rest.len() || n > values.len() || n > signs.len() || n > carries.len() {
        first
    } else {
        let before = (n - 1) as nat;
        minus_after(
            q,
            rest[before as int].0,
            run_minus(q, first, value, carried, literal, ty, rest, signs, values, carries, before),
            signs[before as int],
            may_write(
                rest[before as int].0,
                run_may(q, carried, literal, ty, rest, carries, before),
                carries[before as int],
                if before == 0 {
                    literal
                } else {
                    None
                },
                literal_in(rest[before as int].1),
            ),
            run_type(ty, run_types(q, rest.take(n as int))),
            run_made(q, value, ty, rest, values, n),
        )
    }
}

/// From which argument on a function reads a place, which may have no value.
pub open spec fn places_from(name: Text, len: nat) -> nat {
    if name == "substring"@ {
        1
    } else if name == "indexOf"@ {
        2
    } else {
        len
    }
}

/// The names a script reads as more than a place.
pub open spec fn needed(of: Expr) -> Seq<Text>
    decreases of,
{
    match of.says {
        Says::Field { name, .. } => seq![name@],
        Says::Signed { of: x, .. } => needed(*x),
        Says::Math(first, rest) => if too_long(rest@) {
            Seq::empty()
        } else {
            needed(*first) + run_needed(rest@)
        },
        Says::Call { name, args, .. } => args_needed(args@, places_from(name@, args@.len())),
        _ => Seq::empty(),
    }
}

/// The same of the operands of a run.
pub open spec fn run_needed(of: Seq<(Calc, Expr)>) -> Seq<Text>
    decreases of,
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        run_needed(of.drop_last()) + needed(of.last().1)
    }
}

/// The same of some arguments, those from `from` on being places.
pub open spec fn args_needed(of: Seq<Expr>, from: nat) -> Seq<Text>
    decreases of,
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        args_needed(of.drop_last(), from) + if of.len() - 1 >= from {
            Seq::empty()
        } else {
            needed(of.last())
        }
    }
}

/// Whether a script does not run for some picks: a field it reads has no value,
/// other than as a place, or what it names on the way has none.
pub open spec fn stops(q: Asked, of: Expr, picks: Seq<Value>, place: bool) -> bool
    decreases of,
{
    if literal_in(of) is Some {
        false
    } else {
        match of.says {
            Says::Field { name, .. } => !place && !there(value_of(q, name@)),
            Says::Signed { of: x, .. } => stops(q, *x, picks, place),
            Says::Math(first, rest) => !too_long(rest@) && {
                let k = reads(*first).len() as int;
                ||| stops(q, *first, picks.take(k), place)
                ||| some_operand_stops(q, rest@, picks.skip(k), place)
                ||| exists|n: nat|
                    0 < n && named_after(rest@.len(), n) && (#[trigger] run_made(
                        q,
                        worked(q, *first, picks.take(k)),
                        type_in(q, *first),
                        rest@,
                        worked_each(q, rest@, picks.skip(k)),
                        n,
                    )) is Missing
            },
            Says::Call { name, args, .. } => some_argument_stops(
                q,
                args@,
                picks,
                place,
                places_from(name@, args@.len()),
            ),
            _ => false,
        }
    }
}

/// Whether one of the operands of a run stops it.
pub open spec fn some_operand_stops(
    q: Asked,
    of: Seq<(Calc, Expr)>,
    picks: Seq<Value>,
    place: bool,
) -> bool
    decreases of,
{
    if of.len() == 0 {
        false
    } else {
        let n = run_reads(of.drop_last()).len() as int;
        some_operand_stops(q, of.drop_last(), picks.take(n), place) || stops(
            q,
            of.last().1,
            picks.skip(n),
            place,
        )
    }
}

/// The same of some arguments, those from `from` on being places.
pub open spec fn some_argument_stops(
    q: Asked,
    of: Seq<Expr>,
    picks: Seq<Value>,
    place: bool,
    from: nat,
) -> bool
    decreases of,
{
    if of.len() == 0 {
        false
    } else {
        let n = all_reads(of.drop_last()).len() as int;
        some_argument_stops(q, of.drop_last(), picks.take(n), place, from) || stops(
            q,
            of.last(),
            picks.skip(n),
            place || of.len() - 1 >= from,
        )
    }
}

/// A number that is 0 with a sign: `-1.5 * 0` is `-0.0`. A sign is carried only where Java
/// computes a double, also of what an event writes as a whole number.
pub open spec fn signed_zero(of: Value, minus: bool) -> Value {
    if of == Value::Real(0u64) || of == Value::Real(0x8000_0000_0000_0000u64) || of == Value::Int(0)
        && minus {
        Value::Real(
            if minus {
                0x8000_0000_0000_0000u64
            } else {
                0u64
            },
        )
    } else {
        of
    }
}

/// The same of what a script computes, also of each of several values: no function gives
/// several, but a box may.
pub open spec fn with_zero(of: Value, minus: bool) -> Value {
    match one(of) {
        Value::List(items) if items.len() > 0 => Value::List(
            items.map_values(|x: Value| signed_zero(one(x), minus)),
        ),
        v => if signed_zero(v, minus) == v {
            of
        } else {
            signed_zero(v, minus)
        },
    }
}

/// What a script computes, given one value for each of `reads(of)`, in that
/// order; nothing where it does not run. A field and what a box answers hold no
/// minus zero.
pub open spec fn computed(q: Asked, of: Expr, picks: Seq<Value>) -> Value
    decreases of,
{
    if stops(q, of, picks, false) {
        Value::Missing
    } else if literal_in(of) is Some {
        itself(literal_in(of)->0)
    } else {
        match of.says {
            Says::Field { .. } => with_zero(worked(q, of, picks), false),
            Says::Signed { minus: false, of: x } => computed(q, *x, picks),
            Says::Call { name, args, .. } if !(calc_of(name@) is Some && args@.len()
                == 2) => with_zero(worked(q, of, picks), false),
            _ => if may(q, of) {
                with_zero(worked(q, of, picks), minus(q, of, picks))
            } else {
                // Where no sign is carried none can be minus zero.
                with_zero(worked(q, of, picks), false)
            },
        }
    }
}

/// The values of the operands of a run.
pub open spec fn run_values(q: Asked, of: Seq<(Calc, Expr)>, picks: Seq<Value>) -> Seq<Value>
    decreases of,
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        let n = run_reads(of.drop_last()).len() as int;
        run_values(q, of.drop_last(), picks.take(n)).push(computed(q, of.last().1, picks.skip(n)))
    }
}

// Facts of these --------------------------------------------------------------
/// The type of a literal.
pub open spec fn type_of_written(of: Written) -> Ty {
    match of {
        Written::Null => Ty::Null,
        Written::Text(_) => Ty::Text,
        Written::Int(_) => Ty::Long,
        Written::Real(..) => Ty::Double,
        Written::Bool(_) => Ty::Bool,
        _ => Ty::Unknown,
    }
}

/// A literal reads no field and has the type it is of.
pub proof fn lemma_literal_node(q: Asked, of: Expr)
    requires
        literal_in(of) is Some,
    ensures
        reads(of) == Seq::<(Text, bool)>::empty(),
        type_in(q, of) == type_of_written(literal_in(of)->0),
        !names_a_field(of),
    decreases of,
{
    if let Says::Signed { of: x, .. } = of.says {
        lemma_literal_node(q, *x);
    }
}

proof fn lemma_two_to_positive(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_two_to_positive((n - 1) as nat);
    }
}

/// A double other than minus zero is below 0 where its sign bit is set.
proof fn lemma_scaled_sign(bits: u64)
    requires
        bits != 0x8000_0000_0000_0000u64,
    ensures
        scaled(bits) < 0 <==> bits >= 0x8000_0000_0000_0000u64,
{
    assert(two_to(63) == 0x8000_0000_0000_0000) by (compute);
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    let power = bits as nat / two_to(52) % 2048;
    let digits = bits as nat % two_to(52);
    lemma_two_to_positive((power - 1) as nat);
    if bits > 0x8000_0000_0000_0000u64 {
        assert(power > 0 || digits > 0) by {
            assert(bits > 0x8000_0000_0000_0000u64 ==> (bits / 0x10_0000_0000_0000u64) % 2048 > 0
                || bits % 0x10_0000_0000_0000u64 > 0) by (bit_vector);
        }
        if power > 0 {
            let factor = two_to((power - 1) as nat);
            assert((two_to(52) + digits) * factor > 0) by (nonlinear_arith)
                requires
                    two_to(52) > 0,
                    factor > 0,
            ;
        }
    }
}

/// A number other than minus zero is below 0, as a test finds it, where its sign
/// says so.
pub proof fn lemma_under_number(q: Asked, v: Value)
    requires
        v is Int || v is Real && v != Value::Real(0x8000_0000_0000_0000u64),
    ensures
        under_zero(q, v) == match v {
            Value::Int(n) => n < 0,
            Value::Real(bits) => bits >= 0x8000_0000_0000_0000u64,
            _ => false,
        },
{
    let k = two_to(1074) as int;
    lemma_two_to_positive(1074);
    reveal_with_fuel(key, 2);
    reveal_with_fuel(keys, 2);
    let zero = seq![Value::Int(0)];
    let lt = told::plain(Op::Lt, Case::Exact);
    let all = listed(one(v));
    assert(all =~= seq![v]);
    let x: int = match v {
        Value::Int(n) => n * k,
        Value::Real(bits) => scaled(bits),
        _ => 0,
    };
    assert(key(v) == Key::Number(x));
    assert(0int * k == 0) by (nonlinear_arith);
    assert(key(Value::Int(0)) == Key::Number(0));
    assert(compare(q.env, q.own, lt, all[0], zero[0]) == said(x < 0));
    match v {
        Value::Int(n) => {
            assert(n * k < 0 <==> n < 0) by (nonlinear_arith)
                requires
                    k > 0,
            ;
        },
        Value::Real(bits) => {
            lemma_scaled_sign(bits);
        },
        _ => {},
    }
}

/// Where no sign is carried beside a value, the value says whether it is below 0.
pub proof fn lemma_unsigned(q: Asked, of: Expr, picks: Seq<Value>)
    requires
        !may(q, of),
    ensures
        minus(q, of, picks) == under_zero(q, worked(q, of, picks)),
    decreases of,
{
    if literal_in(of) is Some {
        let v = itself(literal_in(of)->0);
        assert(worked(q, of, picks) == v);
        assert(may(q, of) == (v == Value::Real(0x8000_0000_0000_0000u64)));
        if v is Int || v is Real {
            lemma_under_number(q, v);
        }
    } else {
        match of.says {
            Says::Signed { minus: false, of: x } => {
                lemma_unsigned(q, *x, picks);
            },
            Says::Signed { .. } => {
                lemma_unsigned_signed(q, of, picks);
            },
            Says::Math(first, rest) => {
                if !too_long(rest@) && rest@.len() == 0 {
                    lemma_unsigned(q, *first, picks.take(reads(*first).len() as int));
                }
                lemma_unsigned_run(q, of, picks);
            },
            _ => {
                lemma_unsigned_other(q, of, picks);
            },
        }
    }
}

proof fn lemma_unsigned_signed(q: Asked, of: Expr, picks: Seq<Value>)
    requires
        !may(q, of),
        literal_in(of) is None,
        of.says matches Says::Signed { minus: true, .. },
    ensures
        minus(q, of, picks) == under_zero(q, worked(q, of, picks)),
{
    hide(under_zero);
    hide(worked);
}

proof fn lemma_unsigned_other(q: Asked, of: Expr, picks: Seq<Value>)
    requires
        !may(q, of),
        literal_in(of) is None,
        !(of.says is Signed),
        !(of.says is Math),
    ensures
        minus(q, of, picks) == under_zero(q, worked(q, of, picks)),
{
    hide(under_zero);
    hide(worked);
}

proof fn lemma_unsigned_run(q: Asked, of: Expr, picks: Seq<Value>)
    requires
        !may(q, of),
        literal_in(of) is None,
        of.says matches Says::Math(first, rest) && (too_long(rest@) || rest@.len() > 0 || {
            let k = reads(*first).len() as int;
            minus(q, *first, picks.take(k)) == under_zero(q, worked(q, *first, picks.take(k)))
        }),
    ensures
        minus(q, of, picks) == under_zero(q, worked(q, of, picks)),
{
    hide(under_zero);
    hide(combined);
    if let Says::Math(first, rest) = of.says {
        if !too_long(rest@) {
            let k = reads(*first).len() as int;
            lemma_each_len(q, rest@, picks.skip(k));
        }
    }
}

/// What is read of each operand of a run has one place for each.
pub proof fn lemma_each_len(q: Asked, of: Seq<(Calc, Expr)>, picks: Seq<Value>)
    ensures
        worked_each(q, of, picks).len() == of.len(),
        minus_each(q, of, picks).len() == of.len(),
        may_each(q, of).len() == of.len(),
    decreases of.len(),
{
    if of.len() > 0 {
        let n = run_reads(of.drop_last()).len() as int;
        lemma_each_len(q, of.drop_last(), picks.take(n));
    }
}

/// What a run has come to asks only the operands before it.
pub proof fn lemma_run_prefix(
    q: Asked,
    first: Value,
    ty: Ty,
    rest: Seq<(Calc, Expr)>,
    values: Seq<Value>,
    more: Seq<Value>,
    n: nat,
)
    requires
        n <= values.len(),
        values.len() <= more.len(),
        more.take(values.len() as int) == values,
    ensures
        run_made(q, first, ty, rest, values, n) == run_made(q, first, ty, rest, more, n),
    decreases n,
{
    if n > 0 && n <= rest.len() {
        assert(values[n - 1] == more.take(values.len() as int)[n - 1]);
        lemma_run_prefix(q, first, ty, rest, values, more, (n - 1) as nat);
    }
}

// Numbers --------------------------------------------------------------------
/// The place of a double in Java's order, in which "minus zero is before zero".
pub open spec fn place_of(bits: u64) -> int {
    if bits >= 0x8000_0000_0000_0000 {
        -(bits - 0x8000_0000_0000_0000) - 1
    } else {
        bits as int
    }
}

/// The place of a number beside a double: a whole number as the nearest one.
pub open spec fn as_double(v: Value) -> int {
    match v {
        Value::Real(bits) => place_of(bits),
        Value::Int(n) => match nearest(n, 1) {
            Some(bits) => place_of(bits),
            None => n,
        },
        _ => 0,
    }
}

/// Whether a value is a number.
pub open spec fn is_numeric(v: Value) -> bool {
    v is Int || v is Real
}

/// Whether two values are one number: two whole numbers are compared as such and
/// any other two as doubles.
pub open spec fn same_number(a: Value, b: Value) -> bool {
    if a is Int && b is Int {
        a == b
    } else {
        is_numeric(a) && is_numeric(b) && as_double(a) == as_double(b)
    }
}

/// The first power of two, counted in units of 2^-1074 from the least unit of a
/// `float` (2^-149), at which a number of so many units has 24 bits or fewer.
pub open spec fn float_unit(units: nat, power: nat) -> nat
    decreases 2100 - power,
{
    if power < 2100 && units >= two_to(power + 24) {
        float_unit(units, power + 1)
    } else {
        power
    }
}

/// The `float` nearest to a double, half to even, as a double: past the greatest
/// one an infinity, and the sign stays, also of zero.
pub open spec fn to_float(bits: u64) -> u64 {
    if !is_finite(bits) {
        bits
    } else {
        let units = scaled(bits);
        let size = (if units < 0 {
            -units
        } else {
            units
        }) as nat;
        let power = float_unit(size, 925);
        let near = rounded(size as int, two_to(power) as int, Half::Even) * two_to(power);
        let positive = if near >= two_to(1202) {
            0x7ff0_0000_0000_0000u64
        } else {
            match nearest(near, two_to(1074) as int) {
                Some(of) => of,
                None => 0x7ff0_0000_0000_0000u64,
            }
        };
        if bits >= 0x8000_0000_0000_0000 {
            flipped(positive)
        } else {
            positive
        }
    }
}

// Letters and patterns -------------------------------------------------------
/// Whether two characters are one letter to Java's `equalsIgnoreCase`.
pub open spec fn same_letter(a: char, b: char) -> bool {
    let (x, y) = (one_to_one(Mapping::Upper, a), one_to_one(Mapping::Upper, b));
    a == b || x == y || one_to_one(Mapping::Lower, x) == one_to_one(Mapping::Lower, y)
}

/// Whether two texts are one, "of every letter".
pub open spec fn same_letters(a: Text, b: Text) -> bool {
    a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> same_letter(#[trigger] a[i], b[i])
}

/// Whether a text of `:` or `like` has a wildcard.
pub open spec fn has_wildcard(t: Text) -> bool {
    t.contains('*') || t.contains('?')
}

/// "A pattern of `*` alone, which asks whether there is a value."
pub open spec fn all_stars(t: Text) -> bool {
    t.len() > 0 && forall|i: int| 0 <= i < t.len() ==> #[trigger] t[i] == '*'
}

/// The pattern of `:` and `like`: "`*` and `?` cannot be escaped", and every
/// other character is itself, a `\` too.
pub open spec fn like_shape(t: Text) -> Seq<Shape> {
    Seq::new(
        t.len(),
        |i: int|
            if t[i] == '*' {
                Shape::Run
            } else if t[i] == '?' {
                Shape::One
            } else {
                Shape::Is(seq![t[i]])
            },
    )
}

/// The pattern the index reads for `endsWith` and `stringContains`: Lucene's
/// wildcards, where `\` makes the next character itself, and at the end is
/// itself.
pub open spec fn wildcard_shape(t: Text) -> Seq<Shape>
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else if t[0] == '*' {
        seq![Shape::Run] + wildcard_shape(t.skip(1))
    } else if t[0] == '?' {
        seq![Shape::One] + wildcard_shape(t.skip(1))
    } else if t[0] == '\\' && t.len() > 1 {
        seq![Shape::Is(seq![t[1]])] + wildcard_shape(t.skip(2))
    } else {
        seq![Shape::Is(seq![t[0]])] + wildcard_shape(t.skip(1))
    }
}

/// Whether Java's `.` leaves a character out.
pub open spec fn ends_a_line(c: char) -> bool {
    c == '\n' || c == '\r' || c == '\u{85}' || c == '\u{2028}' || c == '\u{2029}'
}

/// Whether a text is a pattern's in a script, where `*` and `?` "take no end of
/// a line".
pub open spec fn globbed_in_lines(s: Text, p: Seq<Shape>) -> bool
    decreases p.len(), s.len(),
{
    if p.len() == 0 {
        s.len() == 0
    } else {
        match p[0] {
            Shape::Is(t) => starts(s, t) && globbed_in_lines(s.skip(t.len() as int), p.skip(1)),
            Shape::One => s.len() > 0 && !ends_a_line(s[0]) && globbed_in_lines(
                s.skip(1),
                p.skip(1),
            ),
            Shape::Run => globbed_in_lines(s, p.skip(1)) || s.len() > 0 && !ends_a_line(s[0])
                && globbed_in_lines(s.skip(1), p),
        }
    }
}

/// Which text alone a regular expression matches, where one does: Elasticsearch
/// reads it from the automaton, and asks for the text then.
pub uninterp spec fn one_text_in(pattern: Text) -> Option<Text>;

/// Whether a regular expression matches every text.
pub uninterp spec fn matches_all(pattern: Text) -> bool;

/// The texts of some literals: a `null` among them finds nothing.
pub open spec fn patterns_in(among: Seq<Written>) -> Seq<Text> {
    among.filter(|of: Written| of is Text).map_values(|of: Written| of->Text_0)
}

/// The expression of which Elasticsearch asks the two facts above: the one that
/// stands alone, or all of a list as alternatives.
pub open spec fn union_of(patterns: Seq<Text>) -> Text {
    if patterns.len() == 1 {
        patterns[0]
    } else {
        joined(patterns.map_values(|p: Text| "("@ + p + ")"@), "|"@)
    }
}

/// "An empty pattern beside others in `regex`": a box.
pub open spec fn empty_beside(patterns: Seq<Text>) -> bool {
    patterns.len() > 1 && exists|i: int|
        0 <= i < patterns.len() && (#[trigger] patterns[i]).len() == 0
}

/// Whether some expressions together have every text, so that Elasticsearch asks only
/// whether there is a value. An empty one beside others keeps it from telling.
pub open spec fn every_expression(patterns: Seq<Text>) -> bool {
    patterns.len() > 0 && !empty_beside(patterns) && matches_all(union_of(patterns))
}

/// Whether no node says `regex~` of some patterns on a field: a range holds a
/// letter whose other case Lucene's reading does not write out.
pub uninterp spec fn not_folded(patterns: Seq<Text>) -> bool;

/// Whether the module's reader does not read one of some expressions, which Elasticsearch
/// refuses or reads in a way that no node says.
pub open spec fn not_read(folded: bool, patterns: Seq<Text>) -> bool {
    let case = if folded {
        Case::Ascii
    } else {
        Case::Exact
    };
    exists|i: int|
        0 <= i < patterns.len() && !mir_reads(
            Dialect::Lucene,
            #[trigger] patterns[i],
            "s"@,
            case,
            Asks::Whole,
        )
}

/// The same of the expressions that Java is to read for a script.
pub open spec fn not_read_by_java(folded: bool, patterns: Seq<Text>) -> bool {
    let case = if folded {
        Case::Ascii
    } else {
        Case::Exact
    };
    exists|i: int|
        0 <= i < patterns.len() && !mir_reads(
            Dialect::Java,
            #[trigger] patterns[i],
            ""@,
            case,
            Asks::Whole,
        )
}

/// Each expression with its runs of operators made one.
pub open spec fn each_squashed(patterns: Seq<Text>) -> Seq<Text> {
    patterns.map_values(|p: Text| squashed(p, 0, 0))
}

/// Whether the module writes a box for some expressions, not all of every text: an
/// empty one beside others; several that one text alone matches, for Elasticsearch
/// reads them as one; one that the module's dialect does not read; beside a script, one that
/// Java reads otherwise or not at all; and on a field `regex~` that no node says.
/// Elasticsearch has Lucene read each before it runs a script, and refuses the query where
/// that fails: `concat(s, "") regex "\\p{L}"` (measured). Of `a**`, which Java does not read,
/// the script fails (measured).
pub open spec fn unsaid_regex(folded: bool, field: bool, patterns: Seq<Text>) -> bool {
    ||| empty_beside(patterns)
    ||| patterns.len() > 1 && one_text_in(union_of(patterns)) is Some
    ||| patterns.len() > 0 && !(patterns.len() == 1 && one_text_in(patterns[0]) is Some)
        && if field {
        folded && not_folded(each_squashed(patterns)) || not_read(folded, each_squashed(patterns))
    } else {
        (exists|i: int| 0 <= i < patterns.len() && java_differs(#[trigger] patterns[i]))
            || not_read(folded, each_squashed(patterns)) || not_read_by_java(folded, patterns)
    }
}

/// What Elasticsearch alone can say of a value and some patterns.
pub open spec fn regex_box(q: Asked, folded: bool, v: Value, patterns: Seq<Text>) -> bool {
    says_so(
        q.env,
        boxed_name("regex"@, folded),
        seq![v] + patterns.map_values(|p: Text| Value::Str(p)),
    )
}

/// A class whose letters are taken in every case: a single one, and a named set.
/// "`[a-z]` finds no capital."
pub open spec fn class_widened(of: Class) -> Class {
    if of.case is Ascii || (of.of matches Chars::Range(low, high) && low == high) {
        Class { case: Case::Simple, ..of }
    } else {
        of
    }
}

/// The same of an expression read with `Case::Ascii`, which leaves a range as it
/// is written.
pub open spec fn widened(t: Tree) -> Tree
    decreases t,
{
    match t {
        Tree::One(classes, negated) => Tree::One(
            classes.map_values(|of: Class| class_widened(of)),
            negated,
        ),
        Tree::Row(a, b) => Tree::Row(Box::new(widened(*a)), Box::new(widened(*b))),
        Tree::Either(a, b) => Tree::Either(Box::new(widened(*a)), Box::new(widened(*b))),
        Tree::Both(a, b) => Tree::Both(Box::new(widened(*a)), Box::new(widened(*b))),
        Tree::Not(a) => Tree::Not(Box::new(widened(*a))),
        Tree::Group(n, a) => Tree::Group(n, Box::new(widened(*a))),
        Tree::Repeat(a, least, most, how, once) => Tree::Repeat(
            Box::new(widened(*a)),
            least,
            most,
            how,
            once,
        ),
        _ => t,
    }
}

/// Whether an expression of Lucene's dialect has the whole of a text; with
/// `folded`, "of every letter" but in a range. None where it is not read.
pub open spec fn in_lucene(pattern: Text, folded: bool, s: Text) -> Option<bool> {
    if folded {
        match read_lucene(pattern, Case::Ascii) {
            Some(tree) => Some(all_matches(Dialect::Lucene, widened(tree), s, 0, true).len() > 0),
            None => None,
        }
    } else {
        match regex_matches(Dialect::Lucene, pattern, Seq::empty(), Case::Exact, Asks::Whole, s) {
            Some(found) => Some(found.len() > 0),
            None => None,
        }
    }
}

/// Whether one of a field's texts is one that an expression has, in the index.
pub open spec fn has_in_lucene(v: Value, pattern: Text, folded: bool) -> bool {
    exists|i: int|
        0 <= i < listed(one(v)).len() && (one(#[trigger] listed(one(v))[i]) matches Value::Str(s)
            && in_lucene(pattern, folded, s) == Some(true))
}

/// Whether a character repeats what stands before it.
pub open spec fn is_repeat(c: char) -> bool {
    c == '*' || c == '+' || c == '?'
}

/// Where a run of `*`, `+` and `?` ends.
pub open spec fn run_end(p: Text, at: int) -> int
    decreases p.len() - at,
{
    if 0 <= at < p.len() && is_repeat(p[at]) {
        run_end(p, at + 1)
    } else {
        at
    }
}

/// The one operator a run is made: itself where it is one character, and `*`
/// where they differ.
pub open spec fn one_operator(p: Text, from: int, to: int) -> char {
    if forall|i: int| from <= i < to ==> #[trigger] p[i] == p[from] {
        p[from]
    } else {
        '*'
    }
}

/// "Elasticsearch makes one operator of a run of `*`, `+` and `?` in a regular
/// expression, so `**` is the text `*`": from a place on. An escaped character,
/// a class (`inside` 1) and a quoted text (`inside` 2) are left as they are. It takes a
/// `\` for an escape in a quoted text too, where Lucene does not.
pub open spec fn squashed(p: Text, at: int, inside: nat) -> Text
    decreases p.len() - at,
{
    if !(0 <= at < p.len()) {
        Seq::empty()
    } else if p[at] == '\\' && at + 1 < p.len() {
        seq![p[at], p[at + 1]] + squashed(p, at + 2, inside)
    } else if inside == 0 && is_repeat(p[at]) {
        let end = run_end(p, at + 1);
        if at < end <= p.len() {
            seq![one_operator(p, at, end)] + squashed(p, end, 0)
        } else {
            Seq::empty()
        }
    } else {
        let c = p[at];
        let next: nat = if inside == 0 {
            if c == '[' {
                1
            } else if c == '"' {
                2
            } else {
                0
            }
        } else if inside == 1 && c == ']' || inside == 2 && c == '"' {
            0
        } else {
            inside
        };
        seq![c] + squashed(p, at + 1, next)
    }
}

/// `regex` and `regex~` of the index: "Lucene's dialect over the whole value".
/// Where one text alone matches, the field is asked for that text, and then
/// `regex~` ignores the case of ASCII letters alone.
pub open spec fn index_regex(q: Asked, folded: bool, v: Value, patterns: Seq<Text>) -> bool {
    let all = union_of(patterns);
    if patterns.len() == 0 {
        false
    } else if every_expression(patterns) {
        there(v)
    } else if empty_beside(patterns) {
        regex_box(q, folded, v, patterns)
    } else if one_text_in(all) is Some {
        one_meets(
            q.env,
            q.own,
            Op::Eq,
            if folded {
                Case::Ascii
            } else {
                Case::Exact
            },
            v,
            seq![Value::Str(one_text_in(all)->0)],
        )
    } else {
        index_expression(folded, v, patterns)
    }
}

/// The same of expressions that more than one text matches, in which a run of
/// operators is one. One that is not read is a box ([`unsaid_regex`]).
pub open spec fn index_expression(folded: bool, v: Value, patterns: Seq<Text>) -> bool {
    let run = each_squashed(patterns);
    exists|i: int| 0 <= i < run.len() && has_in_lucene(v, #[trigger] run[i], folded)
}

/// `:`, `like` and `like~` of the index, for one text. They ignore the case of
/// ASCII letters alone, `like` of none.
pub open spec fn index_like(q: Asked, how: How, v: Value, t: Text) -> bool {
    let case = if how is Like {
        Case::Exact
    } else {
        Case::Ascii
    };
    if !has_wildcard(t) {
        // "`like \"\"` finds no empty text in the index, and `: \"\"` does."
        (t.len() > 0 || how is Is) && one_meets(q.env, q.own, Op::Eq, case, v, seq![Value::Str(t)])
    } else if all_stars(t) {
        there(v)
    } else {
        glob::is_like(v, like_shape(t), case)
    }
}

/// The same for one literal, and `in` and `in~`.
pub open spec fn index_one(q: Asked, how: How, v: Value, of: Written) -> bool {
    let equal = |case: Case| one_meets(q.env, q.own, Op::Eq, case, v, seq![itself(of)]);
    match of {
        Written::Null => false,
        Written::Text(t) => match how {
            How::In => equal(Case::Exact),
            How::InFold => equal(Case::Ascii),
            _ => index_like(q, how, v, t),
        },
        _ => equal(Case::Exact),
    }
}

/// "`:`, `like`, `like~`, `regex`, `regex~`, `in`, `in~`" of the index: whether
/// some value of a field is among these literals. Asked only where the profile
/// says the index answers.
pub open spec fn index_finds(q: Asked, how: How, v: Value, among: Seq<Written>) -> bool {
    if how is Regex || how is RegexFold {
        index_regex(q, how is RegexFold, v, patterns_in(among))
    } else {
        exists|i: int| 0 <= i < among.len() && index_one(q, how, v, #[trigger] among[i])
    }
}

/// Whether Java may read a pattern otherwise than Lucene: "one of
/// `@ ~ & < > # \"` or `(?` in it".
pub open spec fn java_differs(p: Text) -> bool {
    p.contains('@') || p.contains('~') || p.contains('&') || p.contains('<') || p.contains('>')
        || p.contains('#') || p.contains('"') || exists|i: int|
        0 <= i < p.len() - 1 && #[trigger] p[i] == '(' && p[i + 1] == '?'
}

/// Whether an expression of Java's dialect has the whole of a text; with
/// `ascii`, in any case of ASCII letters. None where it is not read.
pub open spec fn in_java(pattern: Text, ascii: bool, s: Text) -> Option<bool> {
    match regex_matches(
        Dialect::Java,
        pattern,
        Seq::empty(),
        if ascii {
            Case::Ascii
        } else {
            Case::Exact
        },
        Asks::Whole,
        s,
    ) {
        Some(found) => Some(found.len() > 0),
        None => None,
    }
}

/// Whether a computed value, or one of several, is a text that such an expression has.
pub open spec fn has_in_java(v: Value, pattern: Text, ascii: bool) -> bool {
    exists|k: int|
        0 <= k < listed(one(v)).len() && (one(#[trigger] listed(one(v))[k]) matches Value::Str(s)
            && in_java(pattern, ascii, s) == Some(true))
}

/// Whether a computed value is a text: as it is written, or `folded`, "of every letter".
/// Elasticsearch refuses a query that asks this of what it knows to be no text
/// (`length(s) : "1"`, measured), so what stands here of another value is the module's.
pub open spec fn is_text(q: Asked, folded: bool, v: Value, t: Text) -> bool {
    if folded {
        as_text(v) matches Some(s) && same_letters(s, t)
    } else {
        one_meets(q.env, q.own, Op::Eq, Case::Exact, v, seq![Value::Str(t)])
    }
}

/// Whether a computed value, or one of several, is a text that a pattern of `:` or `like` has.
pub open spec fn is_in_lines(v: Value, t: Text, case: Case) -> bool {
    exists|k: int|
        0 <= k < listed(one(v)).len() && (one(#[trigger] listed(one(v))[k]) matches Value::Str(s)
            && globbed_in_lines(fold(case, s), like_shape(fold(case, t))))
}

/// `regex` and `regex~` of a computed value: where one text alone matches it is
/// compared with that text, "of every letter" with `~`, and else Java reads the
/// expression.
pub open spec fn script_regex(
    q: Asked,
    folded: bool,
    v: Value,
    patterns: Seq<Text>,
    constant: bool,
) -> bool {
    let all = union_of(patterns);
    let ascii = folded && !constant;
    if patterns.len() == 0 {
        false
    } else if every_expression(patterns) {
        there(v)
    } else if empty_beside(patterns) {
        regex_box(q, folded, v, patterns)
    } else if one_text_in(all) is Some {
        is_text(q, folded, v, one_text_in(all)->0)
    } else if exists|i: int| 0 <= i < patterns.len() && java_differs(#[trigger] patterns[i]) {
        regex_box(q, folded, v, patterns)
    } else {
        exists|i: int| 0 <= i < patterns.len() && has_in_java(v, #[trigger] patterns[i], ascii)
    }
}

/// `:`, `like` and `like~` of a computed value, for one text. Without a wildcard
/// it is compared "of every letter"; a pattern ignores the case of ASCII letters
/// alone, "and beside a constant not at all".
pub open spec fn script_like(q: Asked, how: How, v: Value, t: Text, constant: bool) -> bool {
    let folded = !(how is Like);
    if !has_wildcard(t) {
        is_text(q, folded, v, t)
    } else if all_stars(t) {
        there(v)
    } else {
        let case = if folded && !constant {
            Case::Ascii
        } else {
            Case::Exact
        };
        is_in_lines(v, t, case)
    }
}

/// The same for one literal, and `in` and `in~`. `in` asks of each what `==` does: a text is
/// never a number, and "minus zero is before zero".
pub open spec fn script_one(q: Asked, how: How, v: Value, of: Written, constant: bool) -> bool {
    match of {
        Written::Null => false,
        Written::Text(t) if how is InFold => is_text(q, true, v, t),
        Written::Text(t) if !(how is In) => script_like(q, how, v, t, constant),
        _ => meets(q, v, Sign::Eq, itself(of)),
    }
}

/// The same of one value that a script computed. `constant`: it reads no field.
pub open spec fn script_finds(
    q: Asked,
    how: How,
    v: Value,
    among: Seq<Written>,
    constant: bool,
) -> bool {
    if how is Regex || how is RegexFold {
        script_regex(q, how is RegexFold, v, patterns_in(among), constant)
    } else {
        exists|i: int| 0 <= i < among.len() && script_one(q, how, v, #[trigger] among[i], constant)
    }
}

// The functions that are conditions ------------------------------------------
/// `startsWith`, `endsWith`, `stringContains`, `cidrMatch` of the index: whether
/// some value of a field is so. With `~` it ignores the case of ASCII letters.
pub open spec fn index_holds(
    q: Asked,
    name: Text,
    folded: bool,
    v: Value,
    texts: Seq<Text>,
) -> bool {
    let case = if folded {
        Case::Ascii
    } else {
        Case::Exact
    };
    if name == "startsWith"@ && texts.len() == 1 {
        one_meets(q.env, q.own, Op::Prefix, case, v, seq![Value::Str(texts[0])])
    } else if name == "endsWith"@ && texts.len() == 1 {
        // "Asked for a pattern with the text in it."
        glob::is_like(v, wildcard_shape("*"@ + texts[0]), case)
    } else if name == "stringContains"@ && texts.len() == 1 {
        glob::is_like(v, wildcard_shape("*"@ + texts[0] + "*"@), case)
    } else if name == "cidrMatch"@ {
        // The source is an address: Elasticsearch refuses any other.
        in_one_of(q.env, q.own, v, texts, true)
    } else {
        says_so(
            q.env,
            boxed_name(name, folded),
            seq![v] + texts.map_values(|t: Text| Value::Str(t)),
        )
    }
}

/// What the module's test says of one value beside another, letter for letter:
/// a list stands for what it has.
pub open spec fn test_says(q: Asked, op: Op, a: Value, b: Value) -> bool {
    one_meets(q.env, q.own, op, Case::Exact, a, compared_with(seq![b], Elements::Any))
}

/// A value as a script compares it: with `~`, as the module's `lower` writes it
/// with every letter lowered, which for a text is its lower case in Java.
pub open spec fn compared_in_script(folded: bool, v: Value) -> Value {
    if !folded {
        v
    } else {
        match one(v) {
            Value::Missing | Value::List(_) => Value::Missing,
            x => Value::Str(unicode_lower(group_text(as_text(x)), true)),
        }
    }
}

/// The same of the values a script computed: the source, and then what is looked
/// for. With `~` both are put in lower case. In a script `stringContains(s, t)`
/// is false where `t` is empty, though `startsWith` and `endsWith` find an empty
/// text: over `{s:"abc",t:"b"}`, `{s:"a",t:""}`, Elasticsearch 9.5.6 finds only
/// the first. A missing value is found nowhere, as the test says. Other kinds of
/// values than texts are refused by Elasticsearch, and stand as the test has
/// them.
pub open spec fn script_holds(q: Asked, name: Text, folded: bool, given: Seq<Value>) -> bool {
    if given.len() < 2 {
        false
    } else if name == "cidrMatch"@ {
        in_one_of(q.env, q.own, given[0], given.skip(1).map_values(|v: Value| as_text(v)->0), true)
    } else if given.len() == 2 && (name == "startsWith"@ || name == "endsWith"@ || name
        == "stringContains"@) {
        let s = compared_in_script(folded, given[0]);
        let t = compared_in_script(folded, given[1]);
        if name == "startsWith"@ {
            test_says(q, Op::Prefix, s, t)
        } else if name == "endsWith"@ {
            test_says(q, Op::Suffix, s, t)
        } else {
            test_says(q, Op::Contains, s, t) && !test_says(
                q,
                Op::Eq,
                given[1],
                Value::Str(Seq::empty()),
            )
        }
    } else {
        says_so(q.env, boxed_name(name, folded), given)
    }
}

} // verus!
