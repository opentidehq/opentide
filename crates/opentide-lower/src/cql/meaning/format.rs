//! `format()` (functions-format): a `printf` of fields, in the syntax of Java's
//! `Formatter`.
//!
//! Given a meaning here: `%%`, `%s` (with a precision), `%d` and `%i` (with the
//! flags `,` and `0`), `%x` and `%X` (with `0`), each after `n$`, `<` or
//! nothing. "Blank padding, decimals and dates are a box" (`functions.toml`,
//! `format`), and so is every other specifier.
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Arg;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::between;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    decimal, digits_value, is_number as writes_number, leading, read_number,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::TextUnit;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::values::listed_fields;
#[cfg(verus_keep_ghost)]
use super::{Asked, literal_of, open_name};

verus! {

/// A conversion specification, `%[n$|<][flags][width][.precision]letter`.
pub ghost struct Conversion {
    /// The argument named by `n$`, from 1.
    pub position: Option<nat>,
    /// Whether `<` asks for the argument of the one before.
    pub previous: bool,
    /// The flags.
    pub flags: Text,
    /// The width.
    pub width: Option<nat>,
    /// The precision.
    pub precision: Option<nat>,
    /// The letter.
    pub letter: char,
    /// Where the text goes on.
    pub end: nat,
}

/// How many flags of Java's stand from `at` on.
pub open spec fn flag_run(s: Text) -> nat
    decreases s.len(),
{
    if s.len() > 0 && (s[0] == '-' || s[0] == '#' || s[0] == '+' || s[0] == ' ' || s[0] == '0'
        || s[0] == ',' || s[0] == '(') {
        1 + flag_run(s.skip(1))
    } else {
        0
    }
}

/// The specification that stands after a `%` at `at - 1`.
pub open spec fn conversion(f: Text, at: nat) -> Option<Conversion> {
    let rest = f.skip(at as int);
    let digits = leading(rest);
    let named = digits > 0 && digits < rest.len() && rest[digits as int] == '$';
    let previous = rest.len() > 0 && rest[0] == '<';
    let start: nat = if named {
        digits + 1
    } else if previous {
        1
    } else {
        0
    };
    let after = rest.skip(start as int);
    let flagged = flag_run(after);
    let sized = after.skip(flagged as int);
    let width = leading(sized);
    let pointed = sized.skip(width as int);
    let dotted = pointed.len() > 0 && pointed[0] == '.';
    let precise: nat = if dotted {
        leading(pointed.skip(1))
    } else {
        0
    };
    let taken: nat = if dotted {
        precise + 1
    } else {
        0
    };
    let tail = pointed.skip(taken as int);
    if tail.len() == 0 || (dotted && precise == 0) {
        None
    } else {
        Some(
            Conversion {
                position: if named {
                    Some(digits_value(rest.take(digits as int)))
                } else {
                    None
                },
                previous,
                flags: after.take(flagged as int),
                width: if width > 0 {
                    Some(digits_value(sized.take(width as int)))
                } else {
                    None
                },
                precision: if dotted {
                    Some(digits_value(pointed.skip(1).take(precise as int)))
                } else {
                    None
                },
                letter: tail[0],
                end: (at + start + flagged + width + taken + 1) as nat,
            },
        )
    }
}

/// Whether a specification is one that has a meaning here.
pub open spec fn is_said(c: Conversion) -> bool {
    let zero = c.flags.contains('0');
    let comma = c.flags.contains(',');
    &&& forall|i: int|
        0 <= i < c.flags.len() ==> (#[trigger] c.flags[i] == '0' || c.flags[i]
            == ',')
        // A width pads with zeros or not at all here: blanks are a box.
    &&& zero == c.width is Some
    &&& if c.letter == 's' {
        c.flags.len() == 0
    } else if c.letter == 'd' || c.letter == 'i' {
        c.precision is None
    } else {
        (c.letter == 'x' || c.letter == 'X') && c.precision is None && !comma
    }
}

/// The digits of a whole number in groups of three, the flag `,`.
pub open spec fn grouped(digits: Text) -> Text
    decreases digits.len(),
{
    if digits.len() <= 3 {
        digits
    } else {
        grouped(digits.take(digits.len() - 3)) + seq![','] + digits.skip(digits.len() - 3)
    }
}

/// A sign and digits, with zeros between them up to a width.
pub open spec fn padded(sign: Text, digits: Text, width: Option<nat>) -> Text {
    let zeros: int = match width {
        Some(w) => w - sign.len() - digits.len(),
        None => 0,
    };
    sign + Seq::new(
        if zeros > 0 {
            zeros as nat
        } else {
            0
        },
        |i: int| '0',
    ) + digits
}

/// A hexadecimal digit, in either case.
pub open spec fn hex_digit(d: nat, upper: bool) -> char {
    if d < 10 {
        ('0' as int + d) as char
    } else if upper {
        ('A' as int + d - 10) as char
    } else {
        ('a' as int + d - 10) as char
    }
}

/// The hexadecimal digits of a number.
pub open spec fn hexadecimal(n: nat, upper: bool) -> Text
    decreases n,
{
    if n < 16 {
        seq![hex_digit(n, upper)]
    } else {
        hexadecimal(n / 16, upper).push(hex_digit(n % 16, upper))
    }
}

/// A whole number under `%d`, `%i`, `%x` or `%X`. The last two write a negative
/// one by the 64 bits of its two's complement.
pub open spec fn number_written(n: int, c: Conversion) -> Text {
    if c.letter == 'x' || c.letter == 'X' {
        let bits = if n < 0 {
            (n + 0x1_0000_0000_0000_0000) as nat
        } else {
            n as nat
        };
        padded(Seq::empty(), hexadecimal(bits, c.letter == 'X'), c.width)
    } else {
        let digits = decimal(
            if n < 0 {
                (-n) as nat
            } else {
                n as nat
            },
        );
        padded(
            if n < 0 {
                seq!['-']
            } else {
                Seq::empty()
            },
            if c.flags.contains(',') {
                grouped(digits)
            } else {
                digits
            },
            c.width,
        )
    }
}

/// What a format writes.
pub ghost enum Written {
    /// This text.
    Said(Text),
    /// Nothing: the call gives no value.
    Nothing,
    /// The vendor's answer.
    Vendor,
}

/// A piece before the rest of a text.
pub open spec fn before(piece: Text, rest: Written) -> Written {
    match rest {
        Written::Said(t) => Written::Said(piece + t),
        _ => rest,
    }
}

/// What one specification writes of a value. A value that is missing, or no
/// number where one is asked, is open (profile, `format_missing`: "The page says
/// that format() gives null for a value that is not of the type asked for"):
/// the call gives no value, or writes nothing there, or `null`.
pub open spec fn one_written(q: Asked, c: Conversion, v: Value) -> Written {
    let missing = {
        let nth = (q.env.opened)(open_name("format_missing"@)).nth;
        if nth == 1 {
            Written::Said(Seq::empty())
        } else if nth == 2 {
            Written::Said(seq!['n', 'u', 'l', 'l'])
        } else {
            Written::Nothing
        }
    };
    match as_text(v) {
        None => missing,
        Some(t) => if c.letter == 's' {
            Written::Said(
                match c.precision {
                    Some(p) => between(t, TextUnit::Utf16, 0, p as int),
                    None => t,
                },
            )
        } else {
            match read_number(t) {
                Some(Value::Int(n)) => Written::Said(number_written(n, c)),
                _ => if writes_number(t) {
                    // A number with a fraction, or past 64 bits.
                    Written::Vendor
                } else {
                    missing
                },
            }
        },
    }
}

/// The format from `at` on. `next` is the argument that the next specification
/// without a position takes, `last` the one the last one took.
pub open spec fn formatted(
    q: Asked,
    f: Text,
    values: Seq<Value>,
    at: nat,
    next: nat,
    last: Option<nat>,
) -> Written
    decreases f.len() - at,
{
    if at >= f.len() {
        Written::Said(Seq::empty())
    } else if f[at as int] != '%' {
        before(seq![f[at as int]], formatted(q, f, values, at + 1, next, last))
    } else if at + 1 < f.len() && f[at + 1int] == '%' {
        before(seq!['%'], formatted(q, f, values, at + 2, next, last))
    } else {
        match conversion(f, at + 1) {
            None => Written::Vendor,
            Some(c) => {
                let taken: Option<nat> = if c.position is Some {
                    if c.position->0 > 0 {
                        Some((c.position->0 - 1) as nat)
                    } else {
                        None
                    }
                } else if c.previous {
                    last
                } else {
                    Some(next)
                };
                if !is_said(c) || !(at < c.end <= f.len()) || !(taken matches Some(i) && i
                    < values.len()) {
                    Written::Vendor
                } else {
                    match one_written(q, c, values[taken->0 as int]) {
                        Written::Said(piece) => before(
                            piece,
                            formatted(
                                q,
                                f,
                                values,
                                c.end,
                                if c.position is None && !c.previous {
                                    next + 1
                                } else {
                                    next
                                },
                                taken,
                            ),
                        ),
                        other => other,
                    }
                }
            },
        }
    }
}

/// The value of a format of some values.
pub open spec fn format_of(q: Asked, f: Text, values: Seq<Value>) -> Option<Value> {
    match formatted(q, f, values, 0, 0, None) {
        Written::Said(t) => Some(Value::Str(t)),
        Written::Nothing => Some(Value::Missing),
        Written::Vendor => None,
    }
}

/// The `format()` function: a format that the query writes, and the fields.
/// `timezone` is for dates, which are a box.
pub open spec fn format_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    match (literal_of(q, args, "format"@), listed_fields(q, args, "field"@)) {
        (Some(f), Some(values)) => format_of(q, f, values),
        _ => None,
    }
}

// ---- Facts from the cases
/// "format writes numbers, pads and cuts": `,` groups 3886817, 42 is `2a` and
/// `2A`, `%05d` pads it, and -1 in five places is `-0001`.
proof fn fact_numbers_are_written()
    ensures
        grouped(seq!['3', '8', '8', '6', '8', '1', '7']) == seq![
            '3',
            ',',
            '8',
            '8',
            '6',
            ',',
            '8',
            '1',
            '7',
        ],
        hexadecimal(42, false) == seq!['2', 'a'],
        hexadecimal(42, true) == seq!['2', 'A'],
        padded(Seq::empty(), seq!['4', '2'], Some(5)) == seq!['0', '0', '0', '4', '2'],
        padded(seq!['-'], seq!['1'], Some(5)) == seq!['-', '0', '0', '0', '1'],
{
    reveal_with_fuel(grouped, 3);
    let d = seq!['3', '8', '8', '6', '8', '1', '7'];
    assert(d.take(4) =~= seq!['3', '8', '8', '6']);
    assert(d.skip(4) =~= seq!['8', '1', '7']);
    assert(d.take(4).take(1) =~= seq!['3']);
    assert(d.take(4).skip(1) =~= seq!['8', '8', '6']);
    assert(grouped(d) =~= seq!['3', ',', '8', '8', '6', ',', '8', '1', '7']);
    reveal_with_fuel(hexadecimal, 2);
    assert(hexadecimal(42, false) =~= seq!['2', 'a']);
    assert(hexadecimal(42, true) =~= seq!['2', 'A']);
    assert(padded(Seq::empty(), seq!['4', '2'], Some(5)) =~= seq!['0', '0', '0', '4', '2']);
    assert(padded(seq!['-'], seq!['1'], Some(5)) =~= seq!['-', '0', '0', '0', '1']);
}

/// "format takes arguments by their place": `%2$s/%1$s` of 1 and 2 is `2/1`.
proof fn fact_arguments_by_their_place(q: Asked)
    ensures
        format_of(
            q,
            seq!['%', '2', '$', 's', '/', '%', '1', '$', 's'],
            seq![Value::Str(seq!['1']), Value::Str(seq!['2'])],
        ) == Some(Value::Str(seq!['2', '/', '1'])),
{
    let f = seq!['%', '2', '$', 's', '/', '%', '1', '$', 's'];
    let values = seq![Value::Str(seq!['1']), Value::Str(seq!['2'])];
    reveal_with_fuel(leading, 3);
    reveal_with_fuel(flag_run, 2);
    reveal_with_fuel(digits_value, 2);
    let first = f.skip(1);
    assert(first =~= seq!['2', '$', 's', '/', '%', '1', '$', 's']);
    assert(first.skip(1) =~= seq!['$', 's', '/', '%', '1', '$', 's']);
    assert(leading(first.skip(1)) == 0);
    assert(leading(first) == 1);
    assert(first.take(1) =~= seq!['2']);
    assert(first.take(1).drop_last() =~= Seq::<char>::empty());
    assert(first.skip(2) =~= seq!['s', '/', '%', '1', '$', 's']);
    assert(leading(first.skip(2)) == 0);
    assert(first.skip(2).skip(0) =~= first.skip(2));
    assert(first.skip(2).take(0) =~= Seq::<char>::empty());
    let one_ = conversion(f, 1);
    assert(one_ matches Some(c) && c.position == Some(2nat) && c.letter == 's' && c.end == 4
        && c.flags =~= Seq::<char>::empty() && c.width is None && c.precision is None
        && !c.previous);
    let second = f.skip(6);
    assert(second =~= seq!['1', '$', 's']);
    assert(second.skip(1) =~= seq!['$', 's']);
    assert(leading(second.skip(1)) == 0);
    assert(leading(second) == 1);
    assert(second.take(1) =~= seq!['1']);
    assert(second.take(1).drop_last() =~= Seq::<char>::empty());
    assert(second.skip(2) =~= seq!['s']);
    assert(leading(second.skip(2)) == 0);
    assert(second.skip(2).skip(0) =~= second.skip(2));
    assert(second.skip(2).take(0) =~= Seq::<char>::empty());
    let two = conversion(f, 6);
    assert(two matches Some(c) && c.position == Some(1nat) && c.letter == 's' && c.end == 9
        && c.flags =~= Seq::<char>::empty() && c.width is None && c.precision is None
        && !c.previous);
    assert(formatted(q, f, values, 9, 0, Some(0)) == Written::Said(Seq::empty()));
    assert(formatted(q, f, values, 5, 0, Some(1)) == Written::Said(seq!['1'] + Seq::empty()));
    assert(formatted(q, f, values, 4, 0, Some(1)) == before(
        seq!['/'],
        formatted(q, f, values, 5, 0, Some(1)),
    ));
    assert(formatted(q, f, values, 0, 0, None) == before(
        seq!['2'],
        formatted(q, f, values, 4, 0, Some(1)),
    ));
    assert(seq!['2'] + (seq!['/'] + (seq!['1'] + Seq::<char>::empty())) =~= seq!['2', '/', '1']);
}

/// "format of a missing field": no value, unless the run writes something.
proof fn fact_a_missing_value_is_open(q: Asked, c: Conversion)
    ensures
        (q.env.opened)(open_name("format_missing"@)).nth == 0 ==> one_written(q, c, Value::Missing)
            == Written::Nothing,
        (q.env.opened)(open_name("format_missing"@)).nth == 2 ==> one_written(q, c, Value::Missing)
            == Written::Said(seq!['n', 'u', 'l', 'l']),
{
}

} // verus!
