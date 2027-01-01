//! `format()` (functions-format): "creates formatted strings using printf style",
//! a specifier being `%[argument_index][flags][width][.precision][length]type`.
//!
//! Given a meaning here: `%%`; `%n`, "Newline character"; `%s`, with a precision;
//! `%d` and `%i`, with the flags `,` or `0`; `%x` and `%X`, with `0`. Each after
//! `n$`, `<` or nothing. "If the period is specified without an explicit value for
//! precision, 0 is assumed." The one length that the page lists is `h`, "Signed
//! 32-bit integer", beside none, "Signed 64-bit integer".
//!
//! "Blank padding, decimals and dates are a box" (`functions.toml`, `format`), and
//! so is every other specifier. A call with one such specifier is the vendor's as a
//! whole: nothing is said of a text of which a part is unknown, also where a value
//! before that part is missing.
#![cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes a method for each field of an enum, with no doc"
    )
)]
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
    /// Whether the length `h` is written.
    pub short: bool,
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
#[verifier::opaque]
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
    let measured = pointed.skip(taken as int);
    let short = measured.len() > 0 && measured[0] == 'h';
    let tail = measured.skip(
        if short {
            1int
        } else {
            0int
        },
    );
    if tail.len() == 0 {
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
                short,
                letter: tail[0],
                end: (at + start + flagged + width + taken + if short {
                    2nat
                } else {
                    1nat
                }) as nat,
            },
        )
    }
}

/// The greatest width or precision. "The total length of text + precision + width
/// cannot exceed the MAX_EVENT_SIZE", so no call writes anything near it.
pub open spec fn greatest_size() -> nat {
    0x7fff_ffff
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
    &&& c.width matches Some(w) ==> w <= greatest_size()
    &&& c.precision matches Some(p) ==> p <= greatest_size()
    &&& if c.letter == 's' {
        c.flags.len() == 0 && !c.short
    } else if c.letter == 'd' || c.letter == 'i' {
        c.precision is None
    } else {
        (c.letter == 'x' || c.letter == 'X') && c.precision is None && !comma
    }
}

/// Whether a whole number is one that the length of a specification holds.
pub open spec fn holds(c: Conversion, n: int) -> bool {
    c.short ==> -0x8000_0000 <= n <= 0x7fff_ffff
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
/// one by the bits of its two's complement, 64 of them, or 32 under `h`: "-1 is by
/// default represented using all 64-bits [...] This can for example be brought down
/// to 0xFFFFFFFF by specifying the h length argument."
pub open spec fn number_written(n: int, c: Conversion) -> Text {
    if c.letter == 'x' || c.letter == 'X' {
        let bits = if n < 0 {
            (n + if c.short {
                0x1_0000_0000int
            } else {
                0x1_0000_0000_0000_0000int
            }) as nat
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

/// One part of a text before the rest of it: unknown where either is, else nothing
/// where either is nothing.
pub open spec fn followed(piece: Written, rest: Written) -> Written {
    if piece is Vendor || rest is Vendor {
        Written::Vendor
    } else if piece is Nothing || rest is Nothing {
        Written::Nothing
    } else {
        Written::Said(piece->0 + rest->0)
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
                Some(Value::Int(n)) => if holds(c, n) {
                    Written::Said(number_written(n, c))
                } else {
                    Written::Vendor
                },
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
        followed(Written::Said(seq![f[at as int]]), formatted(q, f, values, at + 1, next, last))
    } else if at + 1 < f.len() && (f[at + 1int] == '%' || f[at + 1int] == 'n') {
        followed(
            Written::Said(
                seq![
                    if f[at + 1int] == '%' {
                        '%'
                    } else {
                        '\n'
                    },
                ],
            ),
            formatted(q, f, values, at + 2, next, last),
        )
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
                    followed(
                        one_written(q, c, values[taken->0 as int]),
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
                    )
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
    reveal(conversion);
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
        && c.flags =~= Seq::<char>::empty() && c.width is None && c.precision is None && !c.previous
        && !c.short);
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
        && c.flags =~= Seq::<char>::empty() && c.width is None && c.precision is None && !c.previous
        && !c.short);
    assert(formatted(q, f, values, 9, 0, Some(0)) == Written::Said(Seq::empty()));
    assert(formatted(q, f, values, 5, 0, Some(1)) == Written::Said(seq!['1'] + Seq::empty()));
    assert(formatted(q, f, values, 4, 0, Some(1)) == followed(
        Written::Said(seq!['/']),
        formatted(q, f, values, 5, 0, Some(1)),
    ));
    assert(formatted(q, f, values, 0, 0, None) == followed(
        Written::Said(seq!['2']),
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
