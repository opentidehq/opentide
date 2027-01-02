//! What `sort`'s keys ask of a text, in the words of the written meaning: whether it is a number
//! and nothing else, whether it starts with one, whether its first digits are zeros. Each pattern
//! of [`mixed`](super::mixed) is here as a [`Pat`], and [`text_patterns`](super::text_patterns)
//! proves that it finds what the predicate beside it says.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    Asks, digits_value, is_exponent, is_number, leading, read_number, regex_matches, unsigned,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Text, key, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Dialect};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{
    blanks, hex_digit, hex_length, hex_value, is_blank, is_hex, octets,
};
#[cfg(verus_keep_ghost)]
use super::mixed::{HUGE, LONG_HEX, MISSPELLED, UNREAD};
#[cfg(verus_keep_ghost)]
use super::patterned::{Item, Pat, Sign, ascii_digit};

verus! {

// ---- The shapes
/// A text behind the blanks at its start.
pub(in crate::spl) open spec fn rest(t: Text) -> Text {
    t.skip(blanks(t) as int)
}

/// How many zeros a text starts with.
pub(in crate::spl) open spec fn zeros(t: Text) -> nat
    decreases t.len(),
{
    if t.len() > 0 && t[0] == '0' {
        1 + zeros(t.skip(1))
    } else {
        0
    }
}

/// A text behind the zeros at its start.
pub(in crate::spl) open spec fn past_zeros(t: Text) -> Text {
    t.skip(zeros(t) as int)
}

/// Whether a text starts with a digit that is not 0.
pub(in crate::spl) open spec fn counts(t: Text) -> bool {
    t.len() > 0 && '1' <= t[0] <= '9'
}

/// Whether the decimal number that a text without a sign starts with has a digit that is not 0,
/// before its power.
pub(in crate::spl) open spec fn nonzero(t: Text) -> bool {
    let v = past_zeros(t);
    counts(v) || (v.len() > 0 && v[0] == '.' && counts(past_zeros(v.skip(1))))
}

/// Whether a text without a sign starts with a hexadecimal number that is not 0.
pub(in crate::spl) open spec fn nonzero_hex(t: Text) -> bool {
    t.len() > 2 && t[0] == '0' && (t[1] == 'x' || t[1] == 'X') && {
        let v = past_zeros(t.skip(2));
        v.len() > 0 && hex_digit(v[0]) is Some
    }
}

/// How long the decimal number is that a text without a sign starts with; 0 where there is none.
pub(in crate::spl) open spec fn decimal_length(t: Text) -> nat {
    let whole = leading(t);
    let more = t.skip(whole as int);
    let mantissa = if more.len() > 0 && more[0] == '.' && whole + leading(more.skip(1)) > 0 {
        whole + 1 + leading(more.skip(1))
    } else {
        whole
    };
    if mantissa == 0 {
        0
    } else {
        mantissa + power_length(t.skip(mantissa as int))
    }
}

/// How long the power is that a text starts with: `e`, a sign and digits; 0 where there is none.
pub(in crate::spl) open spec fn power_length(t: Text) -> nat {
    if t.len() > 0 && (t[0] == 'e' || t[0] == 'E') && leading(unsigned(t.skip(1))) > 0 {
        (t.len() - unsigned(t.skip(1)).len()) as nat + leading(unsigned(t.skip(1)))
    } else {
        0
    }
}

/// The decimal number that a text starts with, behind its blanks, with its sign.
pub(in crate::spl) open spec fn decimal_start(t: Text) -> Option<Text> {
    let r = rest(t);
    let n = decimal_length(unsigned(r));
    if n == 0 {
        None
    } else {
        Some(r.take((r.len() - unsigned(r).len()) + n))
    }
}

/// Whether a text is a number and nothing else, behind its blanks.
pub(in crate::spl) open spec fn alone(t: Text) -> bool {
    let body = unsigned(rest(t));
    is_number(rest(t)) || (is_hex(body) && hex_length(body.skip(2)) + 2 == body.len())
}

/// Whether a text is digits and nothing else.
pub(in crate::spl) open spec fn all_digits(t: Text) -> bool {
    t.len() > 0 && leading(t) == t.len()
}

/// Whether a text is a whole number as it is mostly written, or no text at all.
pub(in crate::spl) open spec fn plain(t: Text) -> bool {
    let body = if t.len() > 0 && t[0] == '-' {
        t.skip(1)
    } else {
        t
    };
    t.len() == 0 || t == seq!['0'] || (counts(body) && all_digits(body))
}

/// Whether the number that a text starts with is written below 0.
pub(in crate::spl) open spec fn negative(t: Text) -> bool {
    let r = rest(t);
    r.len() > 0 && r[0] == '-' && (nonzero(r.skip(1)) || nonzero_hex(r.skip(1)))
}

/// Whether a text without a sign starts with a zero, and the number it starts with is 0.
pub(in crate::spl) open spec fn starts_zero(t: Text) -> bool {
    t.len() > 0 && t[0] == '0' && !nonzero(t) && !nonzero_hex(t)
}

/// Whether a text starts with a blank, a plus or a point, or with a minus before a point or a zero
/// that is the whole number.
pub(in crate::spl) open spec fn marked(t: Text) -> bool {
    t.len() > 0 && {
        ||| is_blank(t[0]) || t[0] == '+' || t[0] == '.'
        ||| t[0] == '-' && t.len() > 1 && (t[1] == '.' || starts_zero(t.skip(1)))
    }
}

/// Whether a pattern finds something in a text.
pub(in crate::spl) open spec fn found_by(pattern: Text, t: Text) -> bool {
    regex_matches(Dialect::Pcre, pattern, Seq::empty(), Case::Exact, Asks::Part, t) matches Some(ms)
        && ms.len() > 0
}

/// Whether a text is one whose place the keys do not tell: a hexadecimal number with a point or a
/// power, and other spellings of the word for an infinite one.
pub(in crate::spl) open spec fn unread(t: Text) -> bool {
    found_by(UNREAD@, t) || found_by(MISSPELLED@, t)
}

/// Whether a text starts with a number that is too large for a double.
pub(in crate::spl) open spec fn huge(t: Text) -> bool {
    found_by(HUGE@, t)
}

/// Whether the number that a text starts with is so large that a double has others as the same
/// one, as [`mixed::is_long`](super::mixed) asks: 2^53 or more in size, or a hexadecimal one of 14
/// digits or more.
pub(in crate::spl) open spec fn is_long(t: Text) -> bool {
    ||| decimal_start(t) matches Some(x) && read_number(x) matches Some(v) && key(
        v,
    ) matches Key::Number(n) && (n >= 0x20_0000_0000_0000 * two_to(1074) || n
        <= -0x20_0000_0000_0000 * two_to(1074))
    ||| found_by(LONG_HEX@, t)
}

// ---- What a double holds
/// Whether a double holds what the numbers of a text say: none is too large, and one is 0, or below
/// 0, exactly where it is written so; the number a text starts with is below 2^53 in size, and no
/// [`LONG_HEX`] is found in it; a hexadecimal one is below 2^53, and each of an address below 2^52.
/// The meaning reads `1e400` as 1e40, which is not what Splunk does ([`HUGE`]), and a double has
/// `5e-400` as 0. Splunk compares two numbers as doubles, and the meaning (`sort_number`) compares
/// whole numbers as they are, which is right only below 2^53: a double has 9007199254740992 and
/// 9007199254740993 as one.
pub(in crate::spl) open spec fn in_double(t: Text) -> bool {
    let body = unsigned(rest(t));
    &&& !huge(t)
    &&& !found_by(LONG_HEX@, t)
    &&& decimal_start(t) matches Some(x) ==> {
        &&& read_number(x) is Some
        &&& key(read_number(x)->0) matches Key::Number(n) && (n == 0 <==> !nonzero(body)) && (n < 0
            <==> nonzero(body) && rest(t)[0] == '-') && -0x20_0000_0000_0000 * two_to(1074) < n
            < 0x20_0000_0000_0000 * two_to(1074)
    }
    &&& is_hex(body) ==> hex_value(body.skip(2).take(hex_length(body.skip(2)) as int))
        < 0x20_0000_0000_0000
    &&& octets(t) matches Some(four) ==> forall|i: int|
        0 <= i < four.len() ==> #[trigger] four[i]
            < 0x10_0000_0000_0000
        // A double has the first two numbers of an address as written: `1.5` is from 1 up to 2.
    &&& octets(t) matches Some(four) ==> (decimal_start(t) matches Some(x) ==> (key(
        read_number(x)->0,
    ) matches Key::Number(n) && four[0] * two_to(1074) <= n < (four[0] + 1) * two_to(
        1074,
    )))
    // Digits too many for 64 bits are a double from 2^63, which `read_number` leaves to the
    // uninterpreted `read_real`: there are none below 2^53.
    &&& all_digits(body) ==> digits_value(body) <= 0x7fff_ffff_ffff_ffff
}

// ---- The patterns
pub(in crate::spl) open spec fn then(a: Pat, sign: Sign, b: Pat) -> Pat {
    Pat::Then(Box::new(a), sign, Box::new(b))
}

pub(in crate::spl) open spec fn either(a: Pat, b: Pat) -> Pat {
    Pat::Either(Box::new(a), Box::new(b))
}

pub(in crate::spl) open spec fn group(a: Pat) -> Pat {
    Pat::Plain(Box::new(a))
}

pub(in crate::spl) open spec fn held(a: Pat) -> Pat {
    Pat::Held(Box::new(a))
}

/// A row of one item.
pub(in crate::spl) open spec fn just(a: Pat) -> Pat {
    then(a, Sign::Once, Pat::Nothing)
}

pub(in crate::spl) open spec fn class(items: Seq<Item>) -> Pat {
    Pat::Class(false, items)
}

/// `[\t-\r ]`.
pub(in crate::spl) open spec fn blank() -> Pat {
    class(seq![Item::Range('\t', '\r'), Item::One(' ')])
}

/// `[+-]`.
pub(in crate::spl) open spec fn plus_minus() -> Pat {
    class(seq![Item::One('+'), Item::One('-')])
}

/// `[xX]`.
pub(in crate::spl) open spec fn ex() -> Pat {
    class(seq![Item::One('x'), Item::One('X')])
}

/// `[0-9a-fA-F]`.
pub(in crate::spl) open spec fn hex_digits() -> Pat {
    class(seq![Item::Range('0', '9'), Item::Range('a', 'f'), Item::Range('A', 'F')])
}

/// `[1-9a-fA-F]`.
pub(in crate::spl) open spec fn hex_counts() -> Pat {
    class(seq![Item::Range('1', '9'), Item::Range('a', 'f'), Item::Range('A', 'F')])
}

/// `[1-9]`.
pub(in crate::spl) open spec fn one_to_nine() -> Pat {
    class(seq![Item::Range('1', '9')])
}

/// `(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?` and then the rest of the row.
pub(in crate::spl) open spec fn decimal_pat(more: Pat) -> Pat {
    let digits = Pat::Digit;
    let point = Pat::Escaped('.');
    let mantissa = either(
        then(digits, Sign::Some, then(point, Sign::Maybe, then(digits, Sign::Many, Pat::Nothing))),
        then(point, Sign::Once, then(digits, Sign::Some, Pat::Nothing)),
    );
    let power = then(
        class(seq![Item::One('e'), Item::One('E')]),
        Sign::Once,
        then(plus_minus(), Sign::Maybe, then(digits, Sign::Some, Pat::Nothing)),
    );
    then(group(mantissa), Sign::Once, then(group(power), Sign::Maybe, more))
}

/// `^[\t-\r ]*` and then the rest of the row.
pub(in crate::spl) open spec fn behind_blanks(more: Pat) -> Pat {
    then(Pat::Start, Sign::Once, then(blank(), Sign::Many, more))
}

/// `NUMBER`.
pub(in crate::spl) open spec fn number_pat() -> Pat {
    behind_blanks(just(held(then(plus_minus(), Sign::Maybe, decimal_pat(Pat::Nothing)))))
}

/// `ALONE`.
pub(in crate::spl) open spec fn alone_pat() -> Pat {
    let hex = then(
        Pat::One('0'),
        Sign::Once,
        then(ex(), Sign::Once, then(hex_digits(), Sign::Some, Pat::Nothing)),
    );
    behind_blanks(
        then(
            plus_minus(),
            Sign::Maybe,
            then(group(either(hex, decimal_pat(Pat::Nothing))), Sign::Once, just(Pat::End)),
        ),
    )
}

/// `HEX`.
pub(in crate::spl) open spec fn hex_pat() -> Pat {
    behind_blanks(
        then(
            held(then(plus_minus(), Sign::Maybe, Pat::Nothing)),
            Sign::Once,
            then(
                Pat::One('0'),
                Sign::Once,
                then(ex(), Sign::Once, just(held(then(hex_digits(), Sign::Some, Pat::Nothing)))),
            ),
        ),
    )
}

/// `ADDRESS`.
pub(in crate::spl) open spec fn address_pat() -> Pat {
    let four = held(then(Pat::Digit, Sign::Some, Pat::Nothing));
    let point = Pat::Escaped('.');
    let last = then(four, Sign::Once, just(Pat::End));
    let third = then(four, Sign::Once, then(point, Sign::Once, last));
    let second = then(four, Sign::Once, then(point, Sign::Once, third));
    then(Pat::Start, Sign::Once, then(four, Sign::Once, then(point, Sign::Once, second)))
}

/// `PLAIN`.
pub(in crate::spl) open spec fn plain_pat() -> Pat {
    let counted = then(
        Pat::One('-'),
        Sign::Maybe,
        then(one_to_nine(), Sign::Once, then(Pat::Digit, Sign::Many, Pat::Nothing)),
    );
    then(
        Pat::Start,
        Sign::Once,
        then(group(either(just(Pat::One('0')), counted)), Sign::Maybe, just(Pat::End)),
    )
}

/// `0*(?:\.0*)?[1-9]`.
pub(in crate::spl) open spec fn nonzero_pat() -> Pat {
    let point = then(Pat::Escaped('.'), Sign::Once, then(Pat::One('0'), Sign::Many, Pat::Nothing));
    then(Pat::One('0'), Sign::Many, then(group(point), Sign::Maybe, just(one_to_nine())))
}

/// `[xX]0*[1-9a-fA-F]`.
pub(in crate::spl) open spec fn nonzero_hex_pat() -> Pat {
    then(ex(), Sign::Once, then(Pat::One('0'), Sign::Many, just(hex_counts())))
}

/// `NEGATIVE`.
pub(in crate::spl) open spec fn negative_pat() -> Pat {
    let hex = then(Pat::One('0'), Sign::Once, nonzero_hex_pat());
    behind_blanks(then(Pat::One('-'), Sign::Once, just(group(either(nonzero_pat(), hex)))))
}

/// `[\t-\r +.]`.
pub(in crate::spl) open spec fn first_mark() -> Pat {
    class(seq![Item::Range('\t', '\r'), Item::One(' '), Item::One('+'), Item::One('.')])
}

/// `\z`, or a character that is none of some.
pub(in crate::spl) open spec fn no_more(but: Seq<Item>) -> Pat {
    group(either(just(Pat::End), just(Pat::Class(true, but))))
}

/// `SIGNED`.
pub(in crate::spl) open spec fn signed_pat() -> Pat {
    let zero = Pat::One('0');
    let digits = Item::Range('0', '9');
    let point = then(
        Pat::Escaped('.'),
        Sign::Once,
        then(zero, Sign::Many, just(no_more(seq![digits]))),
    );
    let end = group(
        either(
            just(Pat::End),
            either(
                just(
                    Pat::Class(true, seq![digits, Item::One('x'), Item::One('X'), Item::One('.')]),
                ),
                point,
            ),
        ),
    );
    let hex = no_more(seq![digits, Item::Range('a', 'f'), Item::Range('A', 'F')]);
    let minus = either(
        just(Pat::Escaped('.')),
        either(
            then(zero, Sign::Some, just(end)),
            either(
                then(zero, Sign::Once, then(zero, Sign::Some, just(ex()))),
                then(zero, Sign::Once, then(ex(), Sign::Once, then(zero, Sign::Many, just(hex)))),
            ),
        ),
    );
    then(
        Pat::Start,
        Sign::Once,
        just(
            group(either(just(first_mark()), then(Pat::One('-'), Sign::Once, just(group(minus))))),
        ),
    )
}

/// `^\d+\z`.
pub(in crate::spl) open spec fn digits_pat() -> Pat {
    then(Pat::Start, Sign::Once, then(Pat::Digit, Sign::Some, just(Pat::End)))
}

/// `^0\d`.
pub(in crate::spl) open spec fn padded_pat() -> Pat {
    then(Pat::Start, Sign::Once, then(Pat::One('0'), Sign::Once, just(Pat::Digit)))
}

} // verus!
