//! What an EQL expression is worth, and how a value is matched: the profile's
//! answers (`data/catalogs/eql/mir/`) and what Elasticsearch 9.5.6 answered, as
//! definitions over `opentide_eql::reading`'s plain tree.
//!
//! Elasticsearch asks the index where a field is compared with a literal, and a
//! script everywhere else. The two match letters and patterns their own ways.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::{Asked, kind, open_name, read_as, unread, value_of};
#[cfg(verus_keep_ghost)]
use crate::esql::value::Ty;
#[cfg(verus_keep_ghost)]
use crate::glob::{self, Part as Shape};
#[cfg(verus_keep_ghost)]
use crate::indexed::{Written, in_one_of, itself, some_value};
#[cfg(verus_keep_ghost)]
use crate::told::{self, one_meets, says_so, second, there};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{Calc, Expr, How, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::address::{ip_text, read_network};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{between, length};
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
use opentide_semantics::text::{
    Asks, contains, digits_value, ends, find, fits, fold, int_text, joined, leading, read_number,
    regex_matches, starts,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::{Mapping, one_to_one, unicode_lower};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one, scaled, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Dialect, Half, Quotient, TextUnit, Whole};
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

/// Whether a function is a condition.
pub open spec fn is_test(name: Text) -> bool {
    name == "startsWith"@ || name == "endsWith"@ || name == "stringContains"@ || name
        == "cidrMatch"@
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
        } else if is_test(name@) {
            Ty::Bool
        } else {
            Ty::Unknown
        },
        Says::And(_) | Says::Or(_) | Says::Not(_) | Says::Compare(..) | Says::Among { .. } => {
            Ty::Bool
        },
        Says::Unnamed(_) | Says::Lineage { .. } | Says::Other(_) => Ty::Unknown,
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

/// An address as Elasticsearch writes it, however the event does:
/// `0:0:0:0:0:0:0:1` is `::1`, and `::ffff:10.0.0.1` is `10.0.0.1`.
pub open spec fn address_written(text: Text) -> Text {
    match read_network(text) {
        Some((six, n, None)) => if six && n / 0x1_0000_0000 == 0xffff {
            ip_text(false, n % 0x1_0000_0000)
        } else {
            ip_text(six, n)
        },
        _ => text,
    }
}

/// How `string` and `concat` write a value of a type. None where nothing here
/// says it: a `double` or a date, "which it writes in Java's form", and where
/// the type is not known a value that is a real number or a time.
pub open spec fn as_written(ty: Ty, v: Value) -> Option<Text> {
    if ty is Double || ty is Time || ty is Unknown && (v is Real || v is Time) {
        None
    } else if ty is Ip {
        match as_text(v) {
            Some(text) => Some(address_written(text)),
            None => None,
        }
    } else {
        as_text(v)
    }
}

/// Whether one of some values is missing.
pub open spec fn some_missing(given: Seq<Value>) -> bool {
    exists|i: int| 0 <= i < given.len() && (#[trigger] given[i]) is Missing
}

/// `concat` and `string`: each argument as a text, one after the other; "null
/// where an argument is".
pub open spec fn texts_joined(q: Asked, name: Text, args: Seq<Expr>, given: Seq<Value>) -> Value {
    if some_missing(given) {
        Value::Missing
    } else if exists|i: int|
        0 <= i < given.len() && as_written(type_in(q, args[i]), #[trigger] given[i]) is None {
        told::answer(q.env, name, given)
    } else {
        Value::Str(
            joined(
                Seq::new(given.len(), |i: int| as_written(type_in(q, args[i]), given[i])->0),
                Seq::empty(),
            ),
        )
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

/// Whether a place in UTF-16 units is between two characters.
pub open spec fn between_two(s: Text, at: int) -> bool {
    exists|k: int| 0 <= k <= s.len() && #[trigger] units(s, k) == at
}

/// The text from one place to another, in UTF-16 units. None where a place is
/// past the end or "in the middle of a character": Elasticsearch gives half of
/// it then, which no text here can hold.
pub open spec fn cut_of(s: Text, from: int, to: int) -> Option<Text> {
    if from <= to && between_two(s, from) && between_two(s, to) {
        Some(between(s, TextUnit::Utf16, from, to))
    } else {
        None
    }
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

/// `substring` of a text: from a place to one that is not in it, in UTF-16
/// units; "a negative place counts from the end".
pub open spec fn sliced(s: Text, start: int, stop: Option<int>) -> Option<Text> {
    let len = length(s, TextUnit::Utf16) as int;
    let from = from_end(start, len);
    let to = match stop {
        None => len,
        Some(stop) => if from_end(stop, len) < len {
            from_end(stop, len)
        } else {
            len
        },
    };
    if from >= to {
        Some(Seq::empty())
    } else {
        cut_of(s, from, to)
    }
}

/// `substring`. A box where a place is not written as a whole number: "a
/// missing place reads as a default", which is Elasticsearch's to apply.
pub open spec fn substring_of(q: Asked, args: Seq<Expr>, given: Seq<Value>) -> Value {
    let other = told::answer(q.env, "substring"@, given);
    let start = place_in(args[1]);
    let ends = args.len() == 3;
    let stop = if ends {
        place_in(args[2])
    } else {
        None
    };
    if start is None || ends && stop is None {
        other
    } else if given[0] is Missing {
        Value::Missing
    } else {
        match as_text(given[0]) {
            Some(s) => match sliced(s, start->0, stop) {
                Some(t) => Value::Str(t),
                None => other,
            },
            None => other,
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
        (Some(part), Some(start)) => if given[0] is Missing {
            Value::Missing
        } else {
            match as_text(given[0]) {
                Some(s) => first_at(
                    lowered_where(folded, s),
                    lowered_where(folded, part),
                    start,
                    0,
                ),
                None => other,
            }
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
/// those in the lower case of the three, and the text is cut from the source.
pub open spec fn found_between(
    s: Text,
    left: Text,
    right: Text,
    greedy: bool,
    folded: bool,
) -> Option<Text> {
    let all = lowered_where(folded, s);
    let (l, r) = (lowered_where(folded, left), lowered_where(folded, right));
    match find(all, l, 0) {
        None => Some(Seq::empty()),
        Some(at) => {
            let start = at + l.len();
            let stop = if greedy {
                last_at(all, r, all.len())
            } else {
                find(all, r, start)
            };
            match stop {
                Some(stop) if stop >= start => cut_of(
                    s,
                    units(all, start as int),
                    units(all, stop as int),
                ),
                _ => Some(Seq::empty()),
            }
        },
    }
}

/// `between`. A box "where a side is empty or not written in the query", as is
/// a `greedy` that is not: a missing one fails the query.
pub open spec fn between_of(q: Asked, folded: bool, args: Seq<Expr>, given: Seq<Value>) -> Value {
    let other = told::answer(q.env, boxed_name("between"@, folded), given);
    let greedy = if args.len() == 4 {
        match literal_in(args[3]) {
            Some(Written::Bool(is)) => Some(is),
            _ => None,
        }
    } else {
        Some(false)
    };
    match (text_in(args[1]), text_in(args[2]), greedy) {
        (Some(left), Some(right), Some(greedy)) => if given[0] is Missing {
            Value::Missing
        } else {
            match as_text(given[0]) {
                Some(s) => match found_between(s, left, right, greedy, folded) {
                    Some(t) => Value::Str(t),
                    None => other,
                },
                None => other,
            }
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
            None => told::answer(q.env, "length"@, given),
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
        texts_joined(q, name, args, given)
    } else if name == "length"@ && n == 1 {
        length_of(q, given)
    } else if name == "substring"@ && (n == 2 || n == 3) {
        substring_of(q, args, given)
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
/// What a script computes, given one value for each of `reads(of)`, in that
/// order.
pub open spec fn computed(q: Asked, of: Expr, picks: Seq<Value>) -> Value
    decreases of,
{
    if literal_in(of) is Some {
        itself(literal_in(of)->0)
    } else {
        match of.says {
            Says::Field { .. } => one(picks[0]),
            Says::Signed { minus, of: x } => if minus {
                negated(computed(q, *x, picks))
            } else {
                computed(q, *x, picks)
            },
            Says::Math(first, rest) => if too_long(rest@) {
                unread(q, of.at)
            } else {
                let n = reads(*first).len() as int;
                run_from(
                    q,
                    computed(q, *first, picks.take(n)),
                    type_in(q, *first),
                    rest@,
                    run_values(q, rest@, picks.skip(n)),
                    rest@.len(),
                )
            },
            Says::Call { name, folded, args } => called(
                q,
                name@,
                folded,
                args@,
                all_values(q, args@, picks),
            ),
            // "An expression in the place of a value that is no value."
            _ => unread(q, of.at),
        }
    }
}

/// The values of some arguments, each from its own picks.
pub open spec fn all_values(q: Asked, of: Seq<Expr>, picks: Seq<Value>) -> Seq<Value>
    decreases of,
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        let n = all_reads(of.drop_last()).len() as int;
        all_values(q, of.drop_last(), picks.take(n)).push(
            one(computed(q, of.last(), picks.skip(n))),
        )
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

/// Whether a value of a field is one that an expression has, in the index.
pub open spec fn has_in_lucene(pattern: Text, folded: bool) -> spec_fn(Value) -> bool {
    |one: Value| one matches Value::Str(s) && in_lucene(pattern, folded, s) == Some(true)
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
/// a class (`inside` 1) and a quoted text (`inside` 2) are left as they are.
pub open spec fn squashed(p: Text, at: int, inside: nat) -> Text
    decreases p.len() - at,
{
    if !(0 <= at < p.len()) {
        Seq::empty()
    } else if inside != 2 && p[at] == '\\' && at + 1 < p.len() {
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
        index_expression(q, folded, v, patterns)
    }
}

/// The same of an expression that more than one text matches, in which a run of
/// operators is one.
pub open spec fn index_expression(q: Asked, folded: bool, v: Value, patterns: Seq<Text>) -> bool {
    let run = patterns.map_values(|p: Text| squashed(p, 0, 0));
    if matches_all(union_of(run)) {
        there(v)
    } else if exists|i: int|
        0 <= i < run.len() && in_lucene(#[trigger] run[i], folded, Seq::empty()) is None {
        regex_box(q, folded, v, patterns)
    } else {
        exists|i: int| 0 <= i < run.len() && some_value(v, has_in_lucene(#[trigger] run[i], folded))
    }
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
    } else if empty_beside(patterns) {
        regex_box(q, folded, v, patterns)
    } else if one_text_in(all) is Some {
        v matches Value::Str(s) && if folded {
            same_letters(s, one_text_in(all)->0)
        } else {
            s == one_text_in(all)->0
        }
    } else if matches_all(all) {
        there(v)
    } else if exists|i: int|
        0 <= i < patterns.len() && (java_differs(#[trigger] patterns[i]) || in_java(
            patterns[i],
            ascii,
            Seq::empty(),
        ) is None) {
        regex_box(q, folded, v, patterns)
    } else {
        v matches Value::Str(s) && exists|i: int|
            0 <= i < patterns.len() && in_java(#[trigger] patterns[i], ascii, s) == Some(true)
    }
}

/// `:`, `like` and `like~` of a computed value, for one text. Without a wildcard
/// it is compared "of every letter"; a pattern ignores the case of ASCII letters
/// alone, "and beside a constant not at all".
pub open spec fn script_like(how: How, v: Value, t: Text, constant: bool) -> bool {
    let folded = !(how is Like);
    if !has_wildcard(t) {
        v matches Value::Str(s) && if folded {
            same_letters(s, t)
        } else {
            s == t
        }
    } else if all_stars(t) {
        there(v)
    } else {
        let case = if folded && !constant {
            Case::Ascii
        } else {
            Case::Exact
        };
        v matches Value::Str(s) && globbed_in_lines(fold(case, s), like_shape(fold(case, t)))
    }
}

/// The same for one literal, and `in` and `in~`.
pub open spec fn script_one(q: Asked, how: How, v: Value, of: Written, constant: bool) -> bool {
    let equal = one_meets(q.env, q.own, Op::Eq, Case::Exact, v, seq![itself(of)]);
    match of {
        Written::Null => false,
        // Also here "minus zero is before zero".
        Written::Int(_) | Written::Real(..) => same_number(v, itself(of)),
        Written::Text(t) => match how {
            How::In => equal,
            How::InFold => v matches Value::Str(s) && same_letters(s, t),
            _ => script_like(how, v, t, constant),
        },
        _ => equal,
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

/// The same of the values a script computed: the source, and then what is looked
/// for. With `~` both are put in lower case, every letter of them. In a script
/// `stringContains(s, "")` is false, though `startsWith` and `endsWith` find an
/// empty text.
pub open spec fn script_holds(q: Asked, name: Text, folded: bool, given: Seq<Value>) -> bool {
    if given.len() < 2 || some_missing(given) {
        false
    } else if name == "cidrMatch"@ {
        in_one_of(q.env, q.own, given[0], given.skip(1).map_values(|v: Value| as_text(v)->0), true)
    } else if given.len() == 2 && (name == "startsWith"@ || name == "endsWith"@ || name
        == "stringContains"@) {
        match (given[0], given[1]) {
            (Value::Str(s), Value::Str(t)) => {
                let (s, t) = (lowered_where(folded, s), lowered_where(folded, t));
                if name == "startsWith"@ {
                    starts(s, t)
                } else if name == "endsWith"@ {
                    ends(s, t)
                } else {
                    t.len() > 0 && contains(s, t)
                }
            },
            _ => false,
        }
    } else {
        says_so(q.env, boxed_name(name, folded), given)
    }
}

} // verus!
