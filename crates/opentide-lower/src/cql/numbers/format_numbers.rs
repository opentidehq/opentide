//! `format()`'s whole numbers: `%d`, `%i`, `%x` and `%X`, with the flags `,` and `0`, a
//! width and the length `h`.
//!
//! What is proved: the term is worth the text that `meaning`'s `one_written` says of the
//! value, `missing` where it says the value is none, and the predicate holds exactly where
//! it says nothing ([`lemma_one_written`], [`Lowerer::number_shown`]).
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken as taken_by};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    all_texts, call, format_number, function, group_text, grouped as module_grouped, in_base,
    length, padded as module_padded, some_list, some_missing, trimmed_start,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    decimal, digits_value, fits, int_text, is_exponent, is_number, joined, leading, read_number,
    starts, unsigned,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, key, keys, one, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case as MeansCase, Fraction, Negative, TextUnit, Word as _};
#[cfg(verus_keep_ghost)]
use opentide_semantics::written::lemma_decimal;
use vstd::prelude::*;

use crate::called::concat;
#[cfg(verus_keep_ghost)]
use crate::called::{
    all_worth, comes_out, lemma_call_worth, lemma_called, lemma_calls, lemma_option, made_call,
    together,
};
use crate::cast::as_a;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::Reads as _;
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each, put_in, says_term, terms_say};
#[cfg(verus_keep_ghost)]
use crate::placed::each_when;
use crate::placed::{all, any, both, not, term};
#[cfg(verus_keep_ghost)]
use crate::tested::asking;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, lemma_text_worth, true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::words::Case;
use crate::words::TextUnit as Unit;
use crate::words::{As, Kind};

use super::super::Lowerer;
#[cfg(verus_keep_ghost)]
use super::super::compared::{lemma_number_compare, lemma_text_compare, text_is};
#[cfg(verus_keep_ghost)]
use super::super::edits::characters::lemma_substring_node;
#[cfg(verus_keep_ghost)]
use super::super::meaning::format::{
    Conversion, Written, grouped, hex_digit, hexadecimal, holds, number_written, one_written,
    padded,
};
#[cfg(verus_keep_ghost)]
use super::super::meaning::numbers::all_digits;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, counted, open_name, ordered};
#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;
use super::super::texts::chosen_if;
#[cfg(verus_keep_ghost)]
use super::based::{from_on_of, lemma_char_length, lemma_skip_out};
#[cfg(verus_keep_ghost)]
use super::digit_texts::{
    among, is_digit, lemma_read_digits, lemma_without_noughts, of_digits, shortest,
};
#[cfg(verus_keep_ghost)]
use super::parsed::stripped;

/// The names of keys and functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// The names of all functions and of the options that are written here.
#[cfg(verus_keep_ghost)]
macro_rules! names {
    () => {
        letters![
            "lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join"
            "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil"
            "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part"
            "format_time" "parse_time" "format_number" "call" "args" "lists" "field" "const"
            "base" "width" "decimals" "case" "separator" "negative" "unit" "complement_32"
            "complement_64" "sign" "open" "row"
        ]
    };
}

/// What a specification of a whole number asks for.
#[expect(
    clippy::struct_excessive_bools,
    reason = "the marks of a specification"
)]
#[verus_verify]
#[derive(Clone, Copy)]
pub(in crate::cql) struct Numbered {
    /// `%x` or `%X`.
    pub hex: bool,
    /// `%X`.
    pub upper: bool,
    /// The flag `,`.
    pub comma: bool,
    /// The length `h`.
    pub short: bool,
    /// The width.
    pub width: Option<usize>,
}

verus! {

// ---- What is said
/// The specification that stands for these marks, as far as a number is written by it.
pub(super) open spec fn conversion_of(sh: Numbered) -> Conversion {
    Conversion {
        position: None,
        previous: false,
        flags: if sh.comma {
            seq![',']
        } else {
            Seq::empty()
        },
        width: match sh.width {
            Some(w) => Some(w as nat),
            None => None,
        },
        precision: None,
        short: sh.short,
        letter: if !sh.hex {
            'd'
        } else if sh.upper {
            'X'
        } else {
            'x'
        },
        end: 0,
    }
}

/// Whether the marks are those of a specification.
pub(super) open spec fn shapes(sh: Numbered, c: Conversion) -> bool {
    &&& sh.hex == (c.letter == 'x' || c.letter == 'X')
    &&& sh.hex || c.letter == 'd' || c.letter == 'i'
    &&& sh.upper == (c.letter == 'X')
    &&& sh.comma == c.flags.contains(',')
    &&& sh.short == c.short
    &&& conversion_of(sh).width == c.width
}

/// The whole number that a text writes, where the specification holds it.
pub(super) open spec fn taken(sh: Numbered, t: Text) -> Option<int> {
    match read_number(t) {
        Some(Value::Int(n)) => if holds(conversion_of(sh), n) {
            Some(n)
        } else {
            None
        },
        _ => None,
    }
}

/// The text of a value as the specification writes it, `missing` where the value is
/// none.
pub(super) open spec fn number_value(sh: Numbered, v: Value) -> Value {
    match as_text(v) {
        Some(t) => match taken(sh, t) {
            Some(n) => Value::Str(number_written(n, conversion_of(sh))),
            None => Value::Missing,
        },
        None => Value::Missing,
    }
}

/// Whether nothing is said of a value: a number with a fraction, past 64 bits, or past
/// what the length holds.
pub(super) open spec fn number_unsaid(sh: Numbered, v: Value) -> bool {
    as_text(v) matches Some(t) && is_number(t) && taken(sh, t) is None
}

/// What is written where a value is missing, by the run's reading of it.
pub(super) open spec fn missing_reading(e: Env) -> Written {
    let nth = (e.opened)(open_name("format_missing"@)).nth;
    if nth == 1 {
        Written::Said(Seq::empty())
    } else if nth == 2 {
        Written::Said(seq!['n', 'u', 'l', 'l'])
    } else {
        Written::Nothing
    }
}

/// That is what `meaning` says of a specification of a whole number.
pub(super) proof fn lemma_one_written(q: Asked, c: Conversion, sh: Numbered, v: Value)
    requires
        shapes(sh, c),
    ensures
        one_written(q, c, v) == (if number_unsaid(sh, v) {
            Written::Vendor
        } else {
            match as_text(number_value(sh, v)) {
                Some(t) => Written::Said(t),
                None => missing_reading(q.env),
            }
        }),
{
    let own = conversion_of(sh);
    assert(own.flags.contains(',') == sh.comma) by {
        if sh.comma {
            assert(own.flags[0] == ',');
        }
    }
    assert forall|n: int| #[trigger] number_written(n, c) == number_written(n, own) by {}
    reveal_with_fuel(one, 2);
}

// ---- The texts of a module
/// A text without its first character.
spec fn tail(t: Text) -> Text {
    if t.len() > 0 {
        t.skip(1)
    } else {
        t
    }
}

spec fn unsigned_of(v: Value) -> Value {
    match v {
        Value::Str(t) => Value::Str(unsigned(t)),
        _ => Value::Missing,
    }
}

/// The digits of a base of 16 are those of `meaning`.
proof fn lemma_hexadecimal(n: nat)
    ensures
        in_base(n, 16) == hexadecimal(n, false),
        in_base(n, 16).map_values(|c: char| opentide_semantics::text::ascii_upper(c))
            == hexadecimal(n, true),
    decreases n,
{
    let up = |c: char| opentide_semantics::text::ascii_upper(c);
    if n < 16 {
        lemma_hex_digit(n);
        assert(in_base(n, 16) =~= hexadecimal(n, false));
        assert(in_base(n, 16).map_values(up) =~= hexadecimal(n, true));
    } else {
        vstd::arithmetic::div_mod::lemma_div_decreases(n as int, 16);
        lemma_hexadecimal(n / 16);
        lemma_hex_digit(n % 16);
        let before = in_base(n / 16, 16);
        let last = opentide_semantics::json::hex((n % 16) as int);
        assert(in_base(n, 16) == before.push(last));
        assert(before.push(last).map_values(up) =~= before.map_values(up).push(up(last)));
    }
}

proof fn lemma_hex_digit(d: nat)
    requires
        d < 16,
    ensures
        opentide_semantics::json::hex(d as int) == hex_digit(d, false),
        opentide_semantics::text::ascii_upper(opentide_semantics::json::hex(d as int)) == hex_digit(
            d,
            true,
        ),
{
}

/// The groups of a module are those of `meaning`, and each character of them is a digit
/// or a `,`.
proof fn lemma_grouped(s: Text)
    requires
        of_digits(s),
    ensures
        module_grouped(s, seq![',']) == grouped(s),
        forall|i: int|
            0 <= i < grouped(s).len() ==> is_digit(#[trigger] grouped(s)[i]) || grouped(s)[i]
                == ',',
        s.len() > 0 ==> grouped(s).len() > 0 && is_digit(grouped(s)[0]),
        grouped(s).len() <= 2 * s.len(),
    decreases s.len(),
{
    if s.len() > 3 {
        let p = s.take(s.len() - 3);
        let t = s.skip(s.len() - 3);
        assert forall|i: int| 0 <= i < p.len() implies is_digit(#[trigger] p[i]) by {
            assert(p[i] == s[i]);
        }
        lemma_grouped(p);
        let all = grouped(p) + seq![','] + t;
        assert(grouped(s) == all);
        assert forall|i: int| 0 <= i < all.len() implies is_digit(#[trigger] all[i]) || all[i]
            == ',' by {
            if i < grouped(p).len() {
                assert(all[i] == grouped(p)[i]);
            } else if i > grouped(p).len() {
                assert(all[i] == s[s.len() - 3 + (i - grouped(p).len() - 1)]);
            }
        }
        assert(all[0] == grouped(p)[0]);
    }
}

/// The digits of a number are digits.
proof fn lemma_digits(n: nat)
    ensures
        of_digits(decimal(n)),
        decimal(n).len() > 0,
{
    lemma_decimal(n);
    assert forall|i: int| 0 <= i < decimal(n).len() implies is_digit(#[trigger] decimal(n)[i]) by {}
}

/// Two texts are the same under the comparison of texts, and nothing is the same as
/// nothing.
proof fn lemma_texts_equal(e: Env, own: Map<Text, Text>, v: Value, x: Value)
    requires
        (v is Str || v is Missing) && x is Str || v is Missing && x is Missing,
    ensures
        (compare(e, own, asking(means::Op::Eq, MeansCase::Exact, Some(As::Str)), v, x) is True) == (
        v is Str && v == x),
{
    if x is Str {
        lemma_text_compare(e, own, Op::Eq(None), v, x->Str_0);
        reveal_with_fuel(one, 2);
    } else {
        reveal(compare);
        reveal_with_fuel(one, 2);
    }
}

// ---- Numbers
/// What is trimmed of digits is what stands after them.
proof fn lemma_trim_digits(s: Text)
    ensures
        trimmed_start(s, among("0123456789"@)) == s.skip(leading(s) as int),
        leading(s) <= s.len(),
    decreases s.len(),
{
    reveal_strlit("0123456789");
    let chars = "0123456789"@;
    let f = among(chars);
    assert(chars =~= seq!['0', '1', '2', '3', '4', '5', '6', '7', '8', '9']);
    if s.len() > 0 {
        assert(f(s[0]) == ('0' <= s[0] && s[0] <= '9')) by {
            if '0' <= s[0] && s[0] <= '9' {
                let i = s[0] as int - '0' as int;
                assert(chars[i] == s[0]);
            }
        }
        if f(s[0]) {
            lemma_trim_digits(s.skip(1));
            assert(s.skip(1).skip(leading(s.skip(1)) as int) =~= s.skip(leading(s) as int));
        } else {
            assert(s.skip(0) =~= s);
        }
    } else {
        assert(s.skip(0) =~= s);
    }
}

/// A text is digits and nothing else where that many digits stand at its start.
proof fn lemma_all_leading(s: Text)
    ensures
        leading(s) == s.len() <==> of_digits(s),
        leading(s) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        let later = s.skip(1);
        lemma_all_leading(later);
        if of_digits(s) {
            assert(is_digit(s[0]));
            assert forall|i: int| 0 <= i < later.len() implies is_digit(#[trigger] later[i]) by {
                assert(later[i] == s[i + 1]);
            }
        }
        if leading(s) == s.len() {
            assert forall|i: int| 0 <= i < s.len() implies is_digit(#[trigger] s[i]) by {
                if i > 0 {
                    assert(later[i - 1] == s[i]);
                }
            }
        }
    }
}

/// Whether a text begins with a sign.
spec fn signed(t: Text) -> bool {
    t.len() > 0 && (t[0] == '+' || t[0] == '-')
}

proof fn lemma_starts(t: Text, c: char)
    ensures
        starts(t, seq![c]) <==> (t.len() > 0 && t[0] == c),
{
    if t.len() > 0 {
        assert(t.take(1) =~= seq![t[0]]);
        assert(seq![t[0]][0] == t[0]);
        assert(seq![c][0] == c);
    }
}

/// The pieces of a number's text: what is left after the digits, after a point, and after
/// the digits behind that.
spec fn after_digits(s: Text) -> Text {
    trimmed_start(s, among("0123456789"@))
}

spec fn pointed(rest: Text) -> Text {
    if rest.len() > 0 && rest[0] == '.' {
        tail(rest)
    } else {
        rest
    }
}

/// Whether the pieces are those of a number.
spec fn numeric_pieces(body: Text, rest: Text, after: Text, last: Text) -> bool {
    &&& rest != body || last != after
    &&& last.len() == 0 || ((last.len() > 0 && (last[0] == 'e' || last[0] == 'E')) && all_digits(
        unsigned(tail(last)),
        10,
    ))
}

proof fn lemma_exponent(s: Text)
    ensures
        is_exponent(s) <==> (s.len() == 0 || ((s.len() > 0 && (s[0] == 'e' || s[0] == 'E'))
            && all_digits(unsigned(tail(s)), 10))),
{
    if s.len() > 0 {
        let d = unsigned(s.skip(1));
        lemma_all_leading(d);
        assert(all_digits(d, 10) <==> d.len() > 0 && of_digits(d)) by {
            assert forall|c: char|
                is_digit(c) <==> (#[trigger] super::super::meaning::numbers::digit_in(
                    c,
                    10,
                )) is Some by {}
            if d.len() > 0 && of_digits(d) {
                assert forall|i: int|
                    0 <= i < d.len() implies super::super::meaning::numbers::digit_in(
                    #[trigger] d[i],
                    10,
                ) is Some by {
                    assert(is_digit(d[i]));
                }
            }
            if all_digits(d, 10) {
                assert forall|i: int| 0 <= i < d.len() implies is_digit(#[trigger] d[i]) by {}
            }
        }
    }
}

/// A text is a number exactly where its pieces are those of one.
proof fn lemma_is_number(t: Text)
    ensures
        ({
            let body = unsigned(t);
            let rest = after_digits(body);
            let after = pointed(rest);
            is_number(t) <==> numeric_pieces(body, rest, after, after_digits(after))
        }),
{
    let body = unsigned(t);
    let rest = after_digits(body);
    let after = pointed(rest);
    let last = after_digits(after);
    lemma_trim_digits(body);
    lemma_trim_digits(after);
    let whole = leading(body);
    assert(rest == body.skip(whole as int));
    assert(rest != body <==> whole > 0) by {
        if whole > 0 {
            assert(rest.len() != body.len());
        } else {
            assert(body.skip(0) =~= body);
        }
    }
    assert(last != after <==> leading(after) > 0) by {
        if leading(after) > 0 {
            assert(last.len() != after.len());
        } else {
            assert(after.skip(0) =~= after);
        }
    }
    if rest.len() > 0 && rest[0] == '.' {
        assert(after == rest.skip(1));
        lemma_exponent(last);
    } else {
        lemma_no_more_digits(body);
        assert(leading(after) == 0);
        assert(after.skip(0) =~= after);
        assert(last == rest);
        lemma_exponent(rest);
    }
}

/// No digit stands after the digits at the start.
proof fn lemma_no_more_digits(s: Text)
    ensures
        leading(s.skip(leading(s) as int)) == 0,
        leading(s) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 && '0' <= s[0] && s[0] <= '9' {
        lemma_no_more_digits(s.skip(1));
        assert(s.skip(1).skip(leading(s.skip(1)) as int) =~= s.skip(leading(s) as int));
    } else {
        assert(s.skip(0) =~= s);
    }
}

/// What is left of a whole number's text without its sign and first noughts.
spec fn magnitude(t: Text) -> Text {
    trimmed_start(unsigned(t), among("0"@))
}

/// What the text of a number is cast to writes the same number, sign and digits, exactly
/// where the text is a whole number that 64 bits hold.
#[verifier::spinoff_prover]
proof fn lemma_whole_again(t: Text)
    requires
        all_digits(unsigned(t), 10),
    ensures
        ({
            let n = number::cast(Value::Str(t), Kind::Int, None, Fraction::Cut);
            let m = number::cast(n, Kind::Str, None, Fraction::Cut);
            let back = stripped(stripped(m, seq!['-']), "0"@);
            let same = text_is(back, means::Op::Eq, magnitude(t)) && (starts(t, seq!['-'])
                == text_is(m, means::Op::Prefix, seq!['-']) || magnitude(t) == Seq::<
                char,
            >::empty());
            &&& m is Str || m is Missing
            &&& is_number(t)
            &&& same <==> (read_number(t) matches Some(Value::Int(_)))
            &&& same ==> read_number(t) == Some(n)
        }),
{
    let body = unsigned(t);
    assert forall|c: char|
        is_digit(c) <==> (#[trigger] super::super::meaning::numbers::digit_in(c, 10)) is Some by {}
    assert(of_digits(body)) by {
        assert forall|i: int| 0 <= i < body.len() implies is_digit(#[trigger] body[i]) by {}
    }
    lemma_without_noughts(body);
    lemma_all_leading(body);
    let d = digits_value(body);
    let neg = t.len() > 0 && t[0] == '-';
    let value: int = if neg {
        -(d as int)
    } else {
        d as int
    };
    assert(is_number(t)) by {
        assert(body.skip(leading(body) as int).len() == 0);
    }
    let finite = opentide_semantics::number::is_finite(opentide_semantics::text::read_real(t));
    let nearest = if finite {
        Some(Value::Real(opentide_semantics::text::read_real(t)))
    } else {
        None::<Value>
    };
    assert(read_number(t) == (if fits(value) {
        Some(Value::Int(value))
    } else {
        nearest
    }));
    lemma_starts(t, '-');
    let n = number::cast(Value::Str(t), Kind::Int, None, Fraction::Cut);
    let m = number::cast(n, Kind::Str, None, Fraction::Cut);
    reveal_with_fuel(one, 2);
    assert(number::number(Value::Str(t)) == read_number(t));
    if fits(value) {
        assert(n == Value::Int(value));
        assert(m == Value::Str(int_text(value)));
        lemma_back(value);
    } else {
        assert(n is Missing || (n matches Value::Int(k) && fits(k)));
        if let Value::Int(k) = n {
            assert(m == Value::Str(int_text(k)));
            lemma_back(k);
            let size = if k < 0 {
                (-k) as nat
            } else {
                k as nat
            };
            if shortest(size) == shortest(d) {
                lemma_shortest_once(size, d);
                assert(d > 0);
                assert(magnitude(t).len() > 0) by {
                    lemma_digits(d);
                }
                assert(neg != (k < 0));
            }
        }
    }
}

proof fn lemma_shortest_once(a: nat, b: nat)
    requires
        shortest(a) == shortest(b),
    ensures
        a == b,
{
    lemma_decimal(a);
    lemma_decimal(b);
    if a > 0 && b > 0 {
        assert(digits_value(decimal(a)) == digits_value(decimal(b)));
    }
}

/// The text of a whole number, without its sign and first noughts, and its sign.
proof fn lemma_back(n: int)
    ensures
        stripped(stripped(Value::Str(int_text(n)), seq!['-']), "0"@) == Value::Str(
            shortest(
                if n < 0 {
                    (-n) as nat
                } else {
                    n as nat
                },
            ),
        ),
        starts(int_text(n), seq!['-']) <==> n < 0,
{
    let size = if n < 0 {
        (-n) as nat
    } else {
        n as nat
    };
    let digits = decimal(size);
    lemma_digits(size);
    lemma_decimal(size);
    lemma_starts(int_text(n), '-');
    let dash = among(seq!['-']);
    assert forall|c: char| #[trigger] dash(c) <==> c == '-' by {
        if c == '-' {
            assert(seq!['-'][0] == c);
        }
    }
    assert(is_digit(digits[0]));
    assert(trimmed_start(digits, dash) == digits);
    if n < 0 {
        assert(int_text(n)[0] == '-');
        assert(int_text(n).skip(1) =~= digits);
        assert(trimmed_start(int_text(n), dash) == trimmed_start(digits, dash));
    } else {
        assert(int_text(n) == digits);
    }
    lemma_without_noughts(digits);
}

/// Whether the signs of two texts are alike, or the digits are those of nought.
spec fn signs(v: Value, m: Value, digits: Value) -> bool {
    text_is(v, means::Op::Prefix, seq!['-']) == text_is(m, means::Op::Prefix, seq!['-']) || text_is(
        digits,
        means::Op::Eq,
        Seq::empty(),
    )
}

/// A value cast to a number, and that to a text, is a text or nothing.
proof fn lemma_cast_text(n: Value)
    ensures
        ({
            let m = number::cast(n, Kind::Str, None, Fraction::Cut);
            m is Str || m is Missing
        }),
{
}

proof fn lemma_cast_number(v: Value)
    ensures
        one_string(number::cast(v, Kind::Int, None, Fraction::Cut)),
{
    reveal_with_fuel(one, 2);
}

/// The pieces of `is_whole` hold exactly of a whole number.
proof fn lemma_passes_whole(t: Text)
    ensures
        ({
            let v = Value::Str(t);
            let n = number::cast(v, Kind::Int, None, Fraction::Cut);
            let m = number::cast(n, Kind::Str, None, Fraction::Cut);
            let lv = stripped(stripped(m, seq!['-']), "0"@);
            let rv = stripped(unsigned_of(v), "0"@);
            whole_text(t) <==> (all_digits(unsigned(t), 10) && lv is Str && lv == rv && signs(
                v,
                m,
                rv,
            ))
        }),
{
    let v = Value::Str(t);
    let n = number::cast(v, Kind::Int, None, Fraction::Cut);
    let m = number::cast(n, Kind::Str, None, Fraction::Cut);
    let lv = stripped(stripped(m, seq!['-']), "0"@);
    let rv = stripped(unsigned_of(v), "0"@);
    if whole_text(t) {
        lemma_whole_digits(t);
    }
    if all_digits(unsigned(t), 10) {
        lemma_whole_again(t);
        assert(rv == Value::Str(magnitude(t)));
        reveal_with_fuel(one, 2);
        assert(text_is(lv, means::Op::Eq, magnitude(t)) == (lv is Str && lv == rv));
        assert(text_is(v, means::Op::Prefix, seq!['-']) == starts(t, seq!['-']));
        assert(text_is(rv, means::Op::Eq, Seq::empty()) == (magnitude(t) == Seq::<char>::empty()));
    }
}

/// Whether the two comparisons with the ends of 32 bits hold.
spec fn in_32_bits(w: World, n: Value) -> bool {
    &&& compare(
        w.env,
        w.module.tokenizers,
        asking(means::Op::Ge, MeansCase::Exact, Some(As::Number)),
        n,
        Value::Int(-0x8000_0000),
    ) is True
    &&& compare(
        w.env,
        w.module.tokenizers,
        asking(means::Op::Le, MeansCase::Exact, Some(As::Number)),
        n,
        Value::Int(0x7fff_ffff),
    ) is True
}

proof fn lemma_in_32_bits(w: World, k: int)
    ensures
        in_32_bits(w, Value::Int(k)) == (-0x8000_0000 <= k <= 0x7fff_ffff),
{
    let n = Value::Int(k);
    lemma_number_compare(w.env, w.module.tokenizers, means::Op::Ge, n, Value::Int(-0x8000_0000));
    lemma_number_compare(w.env, w.module.tokenizers, means::Op::Le, n, Value::Int(0x7fff_ffff));
    lemma_int_order(k, -0x8000_0000);
    lemma_int_order(k, 0x7fff_ffff);
}

/// Whether a text is a sign and digits that 64 bits hold.
spec fn whole_text(t: Text) -> bool {
    read_number(t) matches Some(Value::Int(_))
}

/// Such a text is digits after its sign.
proof fn lemma_whole_digits(t: Text)
    requires
        whole_text(t),
    ensures
        all_digits(unsigned(t), 10),
{
    let body = unsigned(t);
    assert(is_number(t));
    assert(leading(body) == body.len());
    lemma_all_leading(body);
    assert(body.len() > 0) by {
        assert(body.skip(leading(body) as int).len() == 0);
    }
    assert forall|c: char|
        is_digit(c) <==> (#[trigger] super::super::meaning::numbers::digit_in(c, 10)) is Some by {}
    assert forall|i: int| 0 <= i < body.len() implies super::super::meaning::numbers::digit_in(
        #[trigger] body[i],
        10,
    ) is Some by {
        assert(is_digit(body[i]));
    }
}

/// And is cast to its number, which 64 bits hold.
proof fn lemma_whole_cast(t: Text)
    requires
        whole_text(t),
    ensures
        number::cast(Value::Str(t), Kind::Int, None, Fraction::Cut) == read_number(t)->0,
        read_number(t)->0 matches Value::Int(n) && fits(n),
{
    reveal_with_fuel(one, 2);
    assert(number::number(Value::Str(t)) == read_number(t));
}

proof fn lemma_taken_cast(sh: Numbered, t: Text)
    requires
        taken(sh, t) is Some,
    ensures
        number::cast(Value::Str(t), Kind::Int, None, Fraction::Cut) == Value::Int(taken(sh, t)->0),
        fits(taken(sh, t)->0),
        holds(conversion_of(sh), taken(sh, t)->0),
{
    lemma_whole_cast(t);
}

/// The sign of a number and its digits, grouped where asked.
spec fn sign_and_digits(n: int, comma: bool) -> (Text, Text) {
    let size = if n < 0 {
        (-n) as nat
    } else {
        n as nat
    };
    (
        if n < 0 {
            seq!['-']
        } else {
            Seq::empty()
        },
        if comma {
            grouped(decimal(size))
        } else {
            decimal(size)
        },
    )
}

/// Whether two texts are a number's sign and its digits.
spec fn a_number_text(sign: Text, digits: Text) -> bool {
    &&& sign.len() + digits.len() <= 0x7fff_ffff
    &&& sign == Seq::<char>::empty() || sign == seq!['-']
    &&& digits.len() > 0
    &&& is_digit(digits[0])
    &&& forall|i: int| 0 <= i < digits.len() ==> is_digit(#[trigger] digits[i]) || digits[i] == ','
}

proof fn lemma_pieces(n: int, comma: bool)
    requires
        fits(n),
    ensures
        a_number_text(sign_and_digits(n, comma).0, sign_and_digits(n, comma).1),
{
    let size = if n < 0 {
        (-n) as nat
    } else {
        n as nat
    };
    lemma_digits(size);
    lemma_grouped(decimal(size));
    assert(is_digit(decimal(size)[0]));
    assert(two_to(64) == 0x1_0000_0000_0000_0000nat) by {
        vstd::arithmetic::power2::lemma2_to64();
        lemma_two_to(64);
    }
    lemma_short_decimal(size, 64);
}

/// A number below a power of two has few digits.
proof fn lemma_short_decimal(n: nat, k: nat)
    requires
        n < two_to(k),
    ensures
        decimal(n).len() <= k + 1,
    decreases k,
{
    if n >= 10 {
        assert(k > 0);
        assert(two_to(k) == 2 * two_to((k - 1) as nat));
        lemma_short_decimal(n / 10, (k - 1) as nat);
    }
}

proof fn lemma_written_decimal(sh: Numbered, n: int)
    requires
        !sh.hex,
        fits(n),
    ensures
        number_written(n, conversion_of(sh)) == padded(
            sign_and_digits(n, sh.comma).0,
            sign_and_digits(n, sh.comma).1,
            conversion_of(sh).width,
        ),
        conversion_of(sh).width is None || conversion_of(sh).width == Some(0nat) ==> number_written(
            n,
            conversion_of(sh),
        ) == sign_and_digits(n, sh.comma).0 + sign_and_digits(n, sh.comma).1,
{
    let c = conversion_of(sh);
    assert(c.flags.contains(',') == sh.comma) by {
        if sh.comma {
            assert(c.flags[0] == ',');
        }
    }
    let (sign, digits) = sign_and_digits(n, sh.comma);
    lemma_pieces(n, sh.comma);
    if c.width is None || c.width == Some(0nat) {
        assert(padded(sign, digits, c.width) =~= sign + digits);
    }
}

/// The noughts after the sign are those before the digits of one width less.
proof fn lemma_padded_sides(sign: Text, digits: Text, width: nat)
    requires
        sign == Seq::<char>::empty() || sign == seq!['-'],
        digits.len() > 0,
        width > 0,
    ensures
        sign.len() > 0 ==> padded(sign, digits, Some(width)) == sign + module_padded(
            digits,
            if width > 1 {
                (width - 1) as nat
            } else {
                1
            },
        ),
        sign.len() == 0 ==> padded(sign, digits, Some(width)) == sign + module_padded(
            digits,
            width,
        ),
{
    let less: nat = if width > 1 {
        (width - 1) as nat
    } else {
        1
    };
    if sign.len() > 0 {
        assert(padded(sign, digits, Some(width)) =~= sign + module_padded(digits, less));
    } else {
        assert(padded(sign, digits, Some(width)) =~= sign + module_padded(digits, width));
    }
}

/// The noughts of a width without as many as the text is long.
proof fn lemma_padded_from(sign: Text, digits: Text, width: nat)
    ensures
        ({
            let zeros = Seq::new(width, |i: int| '0');
            let long = (sign + digits).len();
            let pad = if long <= zeros.len() {
                zeros.skip(long as int)
            } else {
                Seq::empty()
            };
            padded(sign, digits, Some(width)) == sign + pad + digits
        }),
{
    let zeros = Seq::new(width, |i: int| '0');
    let long = (sign + digits).len();
    let pad = if long <= zeros.len() {
        zeros.skip(long as int)
    } else {
        Seq::empty()
    };
    assert(padded(sign, digits, Some(width)) =~= sign + pad + digits);
}

proof fn lemma_noughts(width: nat)
    requires
        width > 0,
    ensures
        sign_and_digits(0, false).0 + module_padded(sign_and_digits(0, false).1, width) == Seq::new(
            width,
            |i: int| '0',
        ),
{
    let d = decimal(0);
    assert(d =~= seq!['0']);
    assert(sign_and_digits(0, false).0 + module_padded(sign_and_digits(0, false).1, width)
        =~= Seq::new(width, |i: int| '0'));
}

/// Digits begin with no `-`.
proof fn lemma_unsigned_digits(digits: Text)
    requires
        digits.len() > 0,
        is_digit(digits[0]),
    ensures
        trimmed_start(seq!['-'] + digits, among("-"@)) == digits,
{
    reveal_strlit("-");
    let f = among("-"@);
    assert("-"@ =~= seq!['-']);
    assert(f('-')) by {
        assert("-"@[0] == '-');
    }
    assert(!f(digits[0]));
    assert((seq!['-'] + digits).skip(1) =~= digits);
    assert(trimmed_start(digits, f) == digits);
}

proof fn lemma_two_together(a: Text, b: Text)
    ensures
        together(seq![Value::Str(a), Value::Str(b)], Seq::empty()) == Value::Str(a + b),
{
    let values = seq![Value::Str(a), Value::Str(b)];
    reveal_with_fuel(one, 2);
    lemma_texts_of(values, seq![a, b]);
    reveal_with_fuel(joined, 3);
    assert(seq![a, b].drop_last() =~= seq![a]);
    assert(a + Seq::<char>::empty() + b =~= a + b);
}

proof fn lemma_three_together(a: Text, b: Text, c: Text)
    ensures
        together(seq![Value::Str(a), Value::Str(b), Value::Str(c)], Seq::empty()) == Value::Str(
            a + b + c,
        ),
{
    let values = seq![Value::Str(a), Value::Str(b), Value::Str(c)];
    reveal_with_fuel(one, 2);
    lemma_texts_of(values, seq![a, b, c]);
    reveal_with_fuel(joined, 4);
    assert(seq![a, b, c].drop_last() =~= seq![a, b]);
    assert(seq![a, b].drop_last() =~= seq![a]);
    assert(a + Seq::<char>::empty() + b + Seq::<char>::empty() + c =~= a + b + c);
}

proof fn lemma_texts_of(values: Seq<Value>, texts: Seq<Text>)
    requires
        values.len() == texts.len(),
        forall|i: int| 0 <= i < values.len() ==> as_text(#[trigger] values[i]) == Some(texts[i]),
    ensures
        all_texts(values) == Some(texts),
    decreases values.len(),
{
    if values.len() == 0 {
        assert(texts =~= Seq::empty());
    } else {
        let n = values.len() - 1;
        let (before, earlier) = (values.drop_last(), texts.drop_last());
        assert forall|i: int| 0 <= i < before.len() implies as_text(#[trigger] before[i]) == Some(
            earlier[i],
        ) by {
            assert(before[i] == values[i]);
        }
        lemma_texts_of(before, earlier);
        assert(as_text(values[n]) == Some(texts[n]));
        assert(earlier.push(texts[n]) =~= texts);
    }
}

// ---- Calls
/// A call of `length` in characters.
spec fn length_chars() -> means::Function {
    means::Function::Length { unit: means::Choice::Set(TextUnit::Char) }
}

proof fn lemma_length_made(first: formal::Json, r: Term, args: Seq<Term>)
    requires
        first == call_json("length"@, each(args)),
        put_in(first, "unit"@, Unit::Char.formal(), r.formal()),
    ensures
        made_call(r, length_chars(), args),
{
    names!();
    Unit::Char.lemma_reads();
    lemma_calls("length"@, each(args));
    lemma_option(first, "length"@, each(args), "unit"@, Unit::Char.formal(), r.formal());
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == length_chars() && terms_say(
        each(args),
        xs,
    )) by {
        let deep = lemma_called(r.formal(), "length"@, each(args), x);
        reveal(form::function_form);
        reveal(form::length_form);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_length_out(e: Env, s: Text)
    requires
        s.len() <= 0x7fff_ffff,
    ensures
        comes_out(e, length_chars(), seq![Value::Str(s)], Value::Int(s.len() as int)),
{
    hide(length);
    lemma_char_length(s);
    let f = length_chars();
    let args = seq![Value::Str(s)];
    let out = Value::Int(s.len() as int);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, args, false, inner) == Ok::<Value, Stop>(out) by {
        reveal(call);
        let own = args.map_values(|v: Value| one(v));
        assert(own =~= args) by {
            reveal_with_fuel(one, 2);
        }
        assert(!some_missing(own));
        assert(!some_list(own, 0));
        reveal(function);
        assert(taken_by(e, means::Choice::Set(TextUnit::Char)) == TextUnit::Char);
        assert(group_text(as_text(args[0])) == s) by {
            reveal_with_fuel(one, 2);
        }
    }
}

/// `format_number` and the options that are written here.
spec fn number_call(
    base: nat,
    width: Option<nat>,
    upper: bool,
    separator: bool,
    negative: Negative,
) -> means::Function {
    means::Function::FormatNumber {
        base,
        width,
        decimals: None,
        case: upper,
        separator: if separator {
            Some(seq![','])
        } else {
            None
        },
        negative,
    }
}

proof fn lemma_hex_made(
    a: formal::Json,
    b: formal::Json,
    c: formal::Json,
    d: formal::Json,
    r: Term,
    args: Seq<Term>,
    short: bool,
    upper: bool,
    width: Option<nat>,
)
    requires
        a == call_json("format_number"@, each(args)),
        put_in(a, "base"@, formal::Json::Int(16), b),
        put_in(
            b,
            "negative"@,
            formal::Json::Str(
                if short {
                    "complement_32"@
                } else {
                    "complement_64"@
                },
            ),
            c,
        ),
        put_in(
            c,
            "case"@,
            formal::Json::Str(
                if upper {
                    "upper"@
                } else {
                    "lower"@
                },
            ),
            d,
        ),
        width matches Some(k) ==> k > 0 && put_in(
            d,
            "width"@,
            formal::Json::Int(k as int),
            r.formal(),
        ),
        width is None ==> r.formal() == d,
    ensures
        made_call(
            r,
            number_call(
                16,
                width,
                upper,
                false,
                if short {
                    Negative::Complement32
                } else {
                    Negative::Complement64
                },
            ),
            args,
        ),
{
    names!();
    reveal_strlit("upper");
    reveal_strlit("lower");
    let negative = if short {
        Negative::Complement32
    } else {
        Negative::Complement64
    };
    let word = formal::Json::Str(
        if short {
            "complement_32"@
        } else {
            "complement_64"@
        },
    );
    let case_word = formal::Json::Str(
        if upper {
            "upper"@
        } else {
            "lower"@
        },
    );
    lemma_calls("format_number"@, each(args));
    lemma_option(a, "format_number"@, each(args), "base"@, formal::Json::Int(16), b);
    lemma_option(b, "format_number"@, each(args), "negative"@, word, c);
    lemma_option(c, "format_number"@, each(args), "case"@, case_word, d);
    if let Some(k) = width {
        lemma_option(
            d,
            "format_number"@,
            each(args),
            "width"@,
            formal::Json::Int(k as int),
            r.formal(),
        );
    }
    assert("lower"@ != "upper"@) by {
        assert("lower"@[0] == 'l' && "upper"@[0] == 'u');
    }
    assert(get(d, "decimals"@) is None);
    assert(get(d, "separator"@) is None);
    assert(get(d, "width"@) is None);
    assert forall|u: Negative| #[trigger] u.word() == negative.word() implies u == negative by {
        assert("sign"@.len() == 4 && "complement_32"@.len() == 13 && "complement_64"@.len() == 13);
        assert("complement_32"@[11] == '3' && "complement_64"@[11] == '6');
    }
    opentide_semantics::alike::lemma_word(negative, word);
    let f = number_call(16, width, upper, false, negative);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == f && terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "format_number"@, each(args), x);
        reveal(form::function_form);
        reveal(form::format_number_form);
    }
}

proof fn lemma_decimal_made(a: formal::Json, r: Term, args: Seq<Term>, comma: bool)
    requires
        a == call_json("format_number"@, each(args)),
        comma ==> put_in(a, "separator"@, formal::Json::Str(seq![',']), r.formal()),
        !comma ==> r.formal() == a,
    ensures
        made_call(r, number_call(10, None, false, comma, Negative::Sign), args),
{
    names!();
    reveal_strlit("lower");
    lemma_calls("format_number"@, each(args));
    if comma {
        lemma_option(
            a,
            "format_number"@,
            each(args),
            "separator"@,
            formal::Json::Str(seq![',']),
            r.formal(),
        );
    }
    assert(get(a, "base"@) is None);
    assert(get(a, "width"@) is None);
    assert(get(a, "decimals"@) is None);
    assert(get(a, "case"@) is None);
    assert(get(a, "separator"@) is None);
    assert(get(a, "negative"@) is None);
    assert("lower"@ != "upper"@) by {
        assert("lower"@[0] == 'l' && "upper"@[0] == 'u');
    }
    let f = number_call(10, None, false, comma, Negative::Sign);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == f && terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "format_number"@, each(args), x);
        reveal(form::function_form);
        reveal(form::format_number_form);
    }
}

proof fn lemma_wide_made(a: formal::Json, r: Term, args: Seq<Term>, width: nat)
    requires
        width > 0,
        a == call_json("format_number"@, each(args)),
        put_in(a, "width"@, formal::Json::Int(width as int), r.formal()),
    ensures
        made_call(r, number_call(10, Some(width), false, false, Negative::Sign), args),
{
    names!();
    reveal_strlit("lower");
    lemma_calls("format_number"@, each(args));
    lemma_option(
        a,
        "format_number"@,
        each(args),
        "width"@,
        formal::Json::Int(width as int),
        r.formal(),
    );
    assert(get(a, "base"@) is None);
    assert(get(a, "decimals"@) is None);
    assert(get(a, "case"@) is None);
    assert(get(a, "separator"@) is None);
    assert(get(a, "negative"@) is None);
    assert("lower"@ != "upper"@) by {
        assert("lower"@[0] == 'l' && "upper"@[0] == 'u');
    }
    let f = number_call(10, Some(width), false, false, Negative::Sign);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == f && terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "format_number"@, each(args), x);
        reveal(form::function_form);
        reveal(form::format_number_form);
    }
}

/// What such a call gives of a whole number.
#[verifier::spinoff_prover]
proof fn lemma_number_out(e: Env, f: means::Function, n: int)
    requires
        f is FormatNumber,
    ensures
        comes_out(
            e,
            f,
            seq![Value::Int(n)],
            format_number(
                Value::Int(n),
                f->FormatNumber_base,
                f->FormatNumber_width,
                f->FormatNumber_decimals,
                f->FormatNumber_case,
                f->FormatNumber_separator,
                f->FormatNumber_negative,
            ),
        ),
{
    hide(format_number);
    let args = seq![Value::Int(n)];
    let out = format_number(
        Value::Int(n),
        f->FormatNumber_base,
        f->FormatNumber_width,
        f->FormatNumber_decimals,
        f->FormatNumber_case,
        f->FormatNumber_separator,
        f->FormatNumber_negative,
    );
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, args, false, inner) == Ok::<Value, Stop>(out) by {
        reveal(call);
        reveal_with_fuel(one, 2);
        let own = args.map_values(|v: Value| one(v));
        assert(own =~= args);
        assert(!some_missing(own));
        assert(!some_list(own, 0));
        reveal(function);
    }
}

/// A whole number in base 10, without a width.
proof fn lemma_plain_number(n: int, comma: bool)
    ensures
        ({
            let size = if n < 0 {
                (-n) as nat
            } else {
                n as nat
            };
            format_number(
                Value::Int(n),
                10,
                None,
                None,
                false,
                if comma {
                    Some(seq![','])
                } else {
                    None
                },
                Negative::Sign,
            ) == Value::Str(
                (if n < 0 {
                    seq!['-']
                } else {
                    Seq::empty()
                }) + if comma {
                    grouped(decimal(size))
                } else {
                    decimal(size)
                },
            )
        }),
{
    reveal_strlit("-");
    assert("-"@ =~= seq!['-']);
    reveal_with_fuel(one, 2);
    let size = if n < 0 {
        (-n) as nat
    } else {
        n as nat
    };
    lemma_digits(size);
    lemma_grouped(decimal(size));
    let sign = if n < 0 {
        seq!['-']
    } else {
        Seq::empty()
    };
    let front = if comma {
        grouped(decimal(size))
    } else {
        decimal(size)
    };
    assert(number::fraction(Value::Int(n)) == (n, 1int));
    assert(sign + front + Seq::<char>::empty() =~= sign + front);
}

/// The same with a width, which pads the digits.
proof fn lemma_wide_number(n: int, width: nat)
    ensures
        ({
            let size = if n < 0 {
                (-n) as nat
            } else {
                n as nat
            };
            format_number(Value::Int(n), 10, Some(width), None, false, None, Negative::Sign)
                == Value::Str(
                (if n < 0 {
                    seq!['-']
                } else {
                    Seq::empty()
                }) + module_padded(decimal(size), width),
            )
        }),
{
    reveal_strlit("-");
    assert("-"@ =~= seq!['-']);
    reveal_with_fuel(one, 2);
    let size = if n < 0 {
        (-n) as nat
    } else {
        n as nat
    };
    let sign = if n < 0 {
        seq!['-']
    } else {
        Seq::empty()
    };
    let front = module_padded(decimal(size), width);
    assert(number::fraction(Value::Int(n)) == (n, 1int));
    assert(sign + front + Seq::<char>::empty() =~= sign + front);
}

/// The same in base 16, where a negative number is its complement.
#[verifier::spinoff_prover]
proof fn lemma_hex_number(sh: Numbered, n: int, width: Option<nat>, negative: Negative)
    requires
        sh.hex,
        fits(n),
        sh.short ==> -0x8000_0000 <= n <= 0x7fff_ffff,
        width == conversion_of(sh).width || (width is None && sh.width == Some(0usize)),
        negative == if sh.short {
            Negative::Complement32
        } else {
            Negative::Complement64
        },
    ensures
        format_number(Value::Int(n), 16, width, None, sh.upper, None, negative) == Value::Str(
            number_written(n, conversion_of(sh)),
        ),
{
    reveal_with_fuel(one, 2);
    assert(two_to(32) == 0x1_0000_0000nat) by {
        reveal_with_fuel(two_to, 33);
    }
    assert(two_to(64) == 0x1_0000_0000_0000_0000nat) by {
        vstd::arithmetic::power2::lemma2_to64();
        lemma_two_to(64);
    }
    assert(number::fraction(Value::Int(n)) == (n, 1int));
    assert(number::towards_zero(n, 1) == n);
    let bits: nat = if n < 0 {
        (n + if sh.short {
            0x1_0000_0000int
        } else {
            0x1_0000_0000_0000_0000int
        }) as nat
    } else {
        n as nat
    };
    lemma_hexadecimal(bits);
    let c = conversion_of(sh);
    let digits = hexadecimal(bits, sh.upper);
    let wide = match width {
        Some(w) => module_padded(digits, w),
        None => digits,
    };
    assert(number_written(n, c) == padded(Seq::empty(), digits, c.width));
    assert(padded(Seq::empty(), digits, c.width) =~= wide) by {
        lemma_hex_some(bits, sh.upper);
    }
}

proof fn lemma_hex_some(n: nat, upper: bool)
    ensures
        hexadecimal(n, upper).len() > 0,
{
}

proof fn lemma_two_to(n: nat)
    ensures
        two_to(n) == vstd::arithmetic::power2::pow2(n),
    decreases n,
{
    vstd::arithmetic::power2::lemma2_to64();
    if n > 0 {
        lemma_two_to((n - 1) as nat);
        vstd::arithmetic::power2::lemma_pow2_unfold(n);
    }
}

/// Whole numbers stand in their own order.
proof fn lemma_int_order(a: int, b: int)
    ensures
        ordered(opentide_cql::reading::Sign::Le, Value::Int(a), Value::Int(b)) == Value::Bool(
            a <= b,
        ),
        ordered(opentide_cql::reading::Sign::Ge, Value::Int(a), Value::Int(b)) == Value::Bool(
            a >= b,
        ),
{
    let unit = two_to(1074) as int;
    lemma_positive(1074);
    assert(a < b ==> a * unit < b * unit) by (nonlinear_arith)
        requires
            unit > 0,
    ;
    assert(a > b ==> a * unit > b * unit) by (nonlinear_arith)
        requires
            unit > 0,
    ;
    assert(counted(Value::Int(a)) == Some(Value::Int(a)) && counted(Value::Int(b)) == Some(
        Value::Int(b),
    )) by {
        reveal(counted);
    }
    assert(keys(key(Value::Int(a)), key(Value::Int(b))) == opentide_semantics::value::numbers(
        a * unit,
        b * unit,
    ));
}

pub(in crate::cql) proof fn lemma_positive(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_positive((n - 1) as nat);
    }
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// Whether a text begins with a sign.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, *text, s, v)]
                worth(w, *text, s, v) && (v is Str || v is Missing) ==> true_when(w, r, s, v matches Value::Str(t) && signed(t)),
    )]
    fn has_sign(&self, text: &Term, at: ByteSpan) -> Predicate {
        proof! { reveal_strlit("-"); reveal_strlit("+"); }
        let plus = self.begins(text, "+", at);
        let minus = self.begins(text, "-", at);
        proof_decl! { let ghost (a, b) = (plus, minus); }
        let of = vec![plus, minus];
        proof_decl! { let ghost given = of@; }
        let r = any(&self.s, of, at);
        proof! {
            assert("-"@ =~= seq!['-']);
            assert("+"@ =~= seq!['+']);
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, *text, s, v)]
                worth(w, *text, s, v) && (v is Str || v is Missing) implies true_when(w, r, s, v matches Value::Str(t) && signed(t)) by {
                let hold = seq![text_is(v, means::Op::Prefix, "+"@), text_is(v, means::Op::Prefix, "-"@)];
                assert(true_when(w, a, s, hold[0]));
                assert(true_when(w, b, s, hold[1]));
                assert(each_when(w, given, s, hold));
                let some = exists|i: int| 0 <= i < hold.len() && hold[i];
                assert(some <==> (hold[0] || hold[1])) by {
                    if hold[0] || hold[1] {
                        let i: int = if hold[0] { 0 } else { 1 };
                        assert(0 <= i < hold.len() && hold[i]);
                    }
                }
                if let Value::Str(t) = v {
                    lemma_starts(t, '+');
                    lemma_starts(t, '-');
                }
                assert(true_when(w, r, s, some));
            }
        }
        r
    }

    /// A text without its sign.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, *text, s, v)]
                worth(w, *text, s, v) && (v is Str || v is Missing) ==> worth(w, r, s, unsigned_of(v)),
    )]
    fn without_sign(&self, text: &Term, at: ByteSpan) -> Term {
        let sign = self.has_sign(text, at);
        let cut = self.rest_from(text, 1, at);
        let copy = text.again();
        proof_decl! { let ghost (when, so, no) = (sign, cut, copy); }
        let r = chosen_if(sign, cut, copy);
        proof! {
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, *text, s, v)]
                worth(w, *text, s, v) && (v is Str || v is Missing) implies worth(w, r, s, unsigned_of(v)) by {
                assert(worth(w, so, s, from_on_of(v, 1)));
                assert(worth(w, no, s, v));
                assert(true_when(w, when, s, v matches Value::Str(t) && signed(t)));
                if let Value::Str(t) = v {
                    assert(unsigned(t) == if signed(t) { tail(t) } else { t });
                }
            }
        }
        r
    }

    /// Whether the text of one term is that of another; no where both are missing.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value, x: Value|
                #![trigger worth(w, *read, s, v), worth(w, *other, s, x)]
                worth(w, *read, s, v) && worth(w, *other, s, x) && ((v is Str || v is Missing) && x is Str || v is Missing && x is Missing)
                    ==> true_when(w, r, s, v is Str && v == x),
    )]
    fn same_texts(&self, read: &Term, other: &Term) -> Predicate {
        let first = read.again();
        let second = other.again();
        proof_decl! { let ghost (a, b) = (first, second); }
        let r = self.one_test(first, Op::Eq(None), second, As::Str, false);
        proof! {
            assert forall|w: World, s: Scope, v: Value, x: Value|
                #![trigger worth(w, *read, s, v), worth(w, *other, s, x)]
                worth(w, *read, s, v) && worth(w, *other, s, x) && ((v is Str || v is Missing) && x is Str || v is Missing && x is Missing)
                    implies true_when(w, r, s, v is Str && v == x) by {
                assert(worth(w, a, s, v));
                assert(worth(w, b, s, x));
                lemma_texts_equal(w.env, w.module.tokenizers, v, x);
            }
        }
        r
    }

    /// Whether a text is a number.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, *text, s, v)]
                worth(w, *text, s, v) && (v is Str || v is Missing) ==> true_when(w, r, s, v matches Value::Str(t) && is_number(t)),
    )]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    fn reads_as_number(&self, text: &Term, at: ByteSpan) -> Predicate {
        proof! { reveal_strlit("0123456789"); reveal_strlit("."); reveal_strlit("e"); reveal_strlit("E"); reveal_strlit(""); }
        let body = self.without_sign(text, at);
        let rest = self.without_first(&body, "0123456789", at);
        let point = self.begins(&rest, ".", at);
        let cut = self.rest_from(&rest, 1, at);
        let kept = rest.again();
        proof_decl! { let ghost (when, so, no) = (point, cut, kept); }
        let after = chosen_if(point, cut, kept);
        let last = self.without_first(&after, "0123456789", at);
        let same_rest = self.same_texts(&rest, &body);
        let same_last = self.same_texts(&last, &after);
        proof_decl! { let ghost (x1, x2) = (same_rest, same_last); }
        let first_digits = not(&self.s, same_rest, at);
        let later_digits = not(&self.s, same_last, at);
        proof_decl! { let ghost (d1, d2) = (first_digits, later_digits); }
        let of = vec![first_digits, later_digits];
        proof_decl! { let ghost digit_given = of@; }
        let digit = any(&self.s, of, at);
        let copy = last.again();
        proof_decl! { let ghost last_copy = copy; }
        let none = self.against_text(copy, Op::Eq(None), "", false, at);
        let small = self.begins(&last, "e", at);
        let large = self.begins(&last, "E", at);
        let power = self.rest_from(&last, 1, at);
        let exponent = self.without_sign(&power, at);
        let digits = self.only_digits(&exponent, at);
        proof_decl! { let ghost (n0, e1, e2, dg) = (none, small, large, digits); }
        let of = vec![small, large];
        proof_decl! { let ghost e_given = of@; }
        let lettered = any(&self.s, of, at);
        proof_decl! { let ghost l0 = lettered; }
        let written = both(&self.s, lettered, digits, at);
        proof_decl! { let ghost w0 = written; }
        let of = vec![none, written];
        proof_decl! { let ghost end_given = of@; }
        let ending = any(&self.s, of, at);
        proof_decl! { let ghost (g1, g2) = (digit, ending); }
        let r = both(&self.s, digit, ending, at);
        proof! {
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, *text, s, v)]
                worth(w, *text, s, v) && (v is Str || v is Missing) implies true_when(w, r, s, v matches Value::Str(t) && is_number(t)) by {
                let b = unsigned_of(v);
                assert(worth(w, body, s, b));
                let rv = stripped(b, "0123456789"@);
                assert(worth(w, rest, s, rv));
                assert(rv is Str || rv is Missing);
                assert("."@ =~= seq!['.']);
                assert("e"@ =~= seq!['e']);
                assert("E"@ =~= seq!['E']);
                assert(""@ =~= Seq::<char>::empty());
                assert(true_when(w, when, s, text_is(rv, means::Op::Prefix, "."@)));
                assert(worth(w, so, s, from_on_of(rv, 1)));
                assert(worth(w, no, s, rv));
                let av = if text_is(rv, means::Op::Prefix, "."@) { from_on_of(rv, 1) } else { rv };
                assert(worth(w, after, s, av));
                let lv = stripped(av, "0123456789"@);
                assert(worth(w, last, s, lv));
                assert(worth(w, last_copy, s, lv));
                assert(true_when(w, n0, s, text_is(lv, means::Op::Eq, ""@)));
                assert(true_when(w, e1, s, text_is(lv, means::Op::Prefix, "e"@)));
                assert(true_when(w, e2, s, text_is(lv, means::Op::Prefix, "E"@)));
                assert(worth(w, power, s, from_on_of(lv, 1)));
                let xv = unsigned_of(from_on_of(lv, 1));
                assert(worth(w, exponent, s, xv));
                assert(true_when(w, dg, s, xv matches Value::Str(t) && all_digits(t, 10)));
                let lettered_holds = text_is(lv, means::Op::Prefix, "e"@) || text_is(lv, means::Op::Prefix, "E"@);
                let hold = seq![text_is(lv, means::Op::Prefix, "e"@), text_is(lv, means::Op::Prefix, "E"@)];
                assert(each_when(w, e_given, s, hold));
                assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == lettered_holds) by {
                    if lettered_holds {
                        let i: int = if hold[0] { 0 } else { 1 };
                        assert(0 <= i < hold.len() && hold[i]);
                    }
                }
                assert(true_when(w, l0, s, lettered_holds));
                let written_holds = lettered_holds && (xv matches Value::Str(t) && all_digits(t, 10));
                assert(true_when(w, w0, s, written_holds));
                let ends = text_is(lv, means::Op::Eq, ""@) || written_holds;
                let hold = seq![text_is(lv, means::Op::Eq, ""@), written_holds];
                assert(each_when(w, end_given, s, hold));
                assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == ends) by {
                    if ends {
                        let i: int = if hold[0] { 0 } else { 1 };
                        assert(0 <= i < hold.len() && hold[i]);
                    }
                }
                assert(true_when(w, g2, s, ends));
                if let Value::Str(t) = v {
                    let body_text = unsigned(t);
                    let rest_text = after_digits(body_text);
                    assert(rv == Value::Str(rest_text));
                    lemma_starts(rest_text, '.');
                    let after_text = pointed(rest_text);
                    assert(av == Value::Str(after_text));
                    let last_text = after_digits(after_text);
                    assert(lv == Value::Str(last_text));
                    assert(true_when(w, x1, s, rv == b));
                    assert(true_when(w, x2, s, lv == av));
                    let more = rest_text != body_text || last_text != after_text;
                    let hold = seq![rest_text != body_text, last_text != after_text];
                    assert(true_when(w, d1, s, hold[0]));
                    assert(true_when(w, d2, s, hold[1]));
                    assert(each_when(w, digit_given, s, hold));
                    assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == more) by {
                        if more {
                            let i: int = if hold[0] { 0 } else { 1 };
                            assert(0 <= i < hold.len() && hold[i]);
                        }
                    }
                    assert(true_when(w, g1, s, more));
                    lemma_starts(last_text, 'e');
                    lemma_starts(last_text, 'E');
                    assert(last_text == ""@ <==> last_text.len() == 0) by {
                        if last_text.len() == 0 {
                            assert(last_text =~= ""@);
                        }
                    }
                    assert(written_holds == ((last_text.len() > 0 && (last_text[0] == 'e' || last_text[0] == 'E'))
                        && all_digits(unsigned(tail(last_text)), 10)));
                    lemma_is_number(t);
                    assert((more && ends) == is_number(t));
                } else {
                    assert(b is Missing && rv is Missing && av is Missing && lv is Missing);
                    assert(!ends);
                    assert(true_when(w, x1, s, false));
                    assert(true_when(w, x2, s, false));
                    let hold = seq![true, true];
                    assert(true_when(w, d1, s, hold[0]));
                    assert(true_when(w, d2, s, hold[1]));
                    assert(each_when(w, digit_given, s, hold));
                    assert(hold[0]);
                    assert(true_when(w, g1, s, true));
                }
            }
        }
        r
    }

    /// Whether the sign of a number's text is that of another, or the digits write nought.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value, m: Value, x: Value|
                #![trigger worth(w, *text, s, v), worth(w, *back, s, m), worth(w, *digits, s, x)]
                worth(w, *text, s, v) && worth(w, *back, s, m) && worth(w, *digits, s, x) && one_string(v) && one_string(m) && one_string(x)
                    ==> true_when(w, r, s, signs(v, m, x)),
    )]
    fn alike_signs(&self, text: &Term, back: &Term, digits: &Term, at: ByteSpan) -> Predicate {
        proof! { reveal_strlit("-"); reveal_strlit(""); }
        let negative = self.begins(text, "-", at);
        let negative_back = self.begins(back, "-", at);
        proof_decl! { let ghost (p0, p1) = (negative, negative_back); }
        let other = self.begins(text, "-", at);
        let other_back = self.begins(back, "-", at);
        proof_decl! { let ghost (p2, p3) = (other, other_back); }
        let copy = digits.again();
        proof_decl! { let ghost same = copy; }
        let zero = self.against_text(copy, Op::Eq(None), "", false, at);
        let plus = not(&self.s, other, at);
        let plus_back = not(&self.s, other_back, at);
        proof_decl! { let ghost (p4, p5) = (plus, plus_back); }
        let minus_both = both(&self.s, negative, negative_back, at);
        let plus_both = both(&self.s, plus, plus_back, at);
        proof_decl! { let ghost (b0, b1, b2) = (minus_both, plus_both, zero); }
        let of = vec![minus_both, plus_both, zero];
        proof_decl! { let ghost all_of = of@; }
        let r = any(&self.s, of, at);
        proof! {
            assert("-"@ =~= seq!['-']);
            assert(""@ =~= Seq::<char>::empty());
            assert forall|w: World, s: Scope, v: Value, m: Value, x: Value|
                #![trigger worth(w, *text, s, v), worth(w, *back, s, m), worth(w, *digits, s, x)]
                worth(w, *text, s, v) && worth(w, *back, s, m) && worth(w, *digits, s, x) && one_string(v) && one_string(m) && one_string(x)
                    implies true_when(w, r, s, signs(v, m, x)) by {
                let p = text_is(v, means::Op::Prefix, "-"@);
                let q = text_is(m, means::Op::Prefix, "-"@);
                let z = text_is(x, means::Op::Eq, ""@);
                assert(true_when(w, p0, s, p));
                assert(true_when(w, p1, s, q));
                assert(true_when(w, p2, s, p));
                assert(true_when(w, p3, s, q));
                assert(true_when(w, p4, s, !p));
                assert(true_when(w, p5, s, !q));
                assert(true_when(w, b0, s, p && q));
                assert(true_when(w, b1, s, !p && !q));
                assert(worth(w, same, s, x));
                assert(true_when(w, b2, s, z));
                let hold = seq![p && q, !p && !q, z];
                assert(each_when(w, all_of, s, hold));
                assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == signs(v, m, x)) by {
                    if signs(v, m, x) {
                        let i: int = if hold[0] { 0 } else if hold[1] { 1 } else { 2 };
                        assert(0 <= i < hold.len() && hold[i]);
                    }
                }
            }
        }
        r
    }

    /// Whether a text is a whole number that 64 bits hold, sign and digits: the number it
    /// is cast to writes the same sign and the same digits.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, *text, s, v)]
                worth(w, *text, s, v) && (v is Str || v is Missing) ==> true_when(w, r, s, v matches Value::Str(t) && whole_text(t)),
    )]
    fn is_whole(&self, text: &Term, at: ByteSpan) -> Predicate {
        proof! { reveal_strlit("-"); reveal_strlit("0"); }
        let body = self.without_sign(text, at);
        let digits = self.only_digits(&body, at);
        let copy = text.again();
        proof_decl! { let ghost same = copy; }
        let number = as_a(copy, Kind::Int, None);
        proof_decl! { let ghost read = number; }
        let back = as_a(number, Kind::Str, None);
        proof_decl! { let ghost spelled = back; }
        let unsigned_back = self.without_first(&back, "-", at);
        let left = self.without_first(&unsigned_back, "0", at);
        let right = self.without_first(&body, "0", at);
        let equal = self.same_texts(&left, &right);
        let alike = self.alike_signs(text, &back, &right, at);
        proof_decl! { let ghost (d0, c0, c1) = (digits, equal, alike); }
        let of = vec![digits, equal, alike];
        proof_decl! { let ghost parts = of@; }
        let r = all(&self.s, of, at);
        proof! {
            assert("-"@ =~= seq!['-']);
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, *text, s, v)]
                worth(w, *text, s, v) && (v is Str || v is Missing) implies true_when(w, r, s, v matches Value::Str(t) && whole_text(t)) by {
                let b = unsigned_of(v);
                assert(worth(w, body, s, b));
                let digits_hold = b matches Value::Str(t) && all_digits(t, 10);
                assert(true_when(w, d0, s, digits_hold));
                let n = number::cast(v, Kind::Int, None, Fraction::Cut);
                let m = number::cast(n, Kind::Str, None, Fraction::Cut);
                assert(worth(w, same, s, v));
                assert(worth(w, read, s, n));
                assert(worth(w, spelled, s, m));
                lemma_cast_text(n);
                let u = stripped(m, "-"@);
                assert(worth(w, unsigned_back, s, u));
                let lv = stripped(u, "0"@);
                let rv = stripped(b, "0"@);
                assert(worth(w, left, s, lv));
                assert(worth(w, right, s, rv));
                let eq = lv is Str && lv == rv;
                assert(true_when(w, c0, s, eq));
                let same_signs = signs(v, m, rv);
                assert(true_when(w, c1, s, same_signs));
                let hold = seq![digits_hold, eq, same_signs];
                assert(each_when(w, parts, s, hold));
                let whole = digits_hold && eq && same_signs;
                assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == whole) by {
                    assert(hold[0] == digits_hold && hold[1] == eq && hold[2] == same_signs);
                }
                assert(true_when(w, r, s, whole));
                if let Value::Str(t) = v {
                    lemma_passes_whole(t);
                    assert(whole == whole_text(t));
                } else {
                    assert(!digits_hold);
                }
            }
        }
        r
    }

    /// Whether a number is one of 32 bits.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, n: Value| #![trigger worth(w, *number, s, n)]
                worth(w, *number, s, n) && one_string(n) ==> true_when(w, r, s, in_32_bits(w, n)),
    )]
    fn in_range(&self, number: &Term, at: ByteSpan) -> Predicate {
        let first = number.again();
        let second = number.again();
        proof_decl! { let ghost (a, b) = (first, second); }
        let least = term(&self.s, Term::constant(Constant::Int(-0x8000_0000)), at);
        let most = term(&self.s, Term::constant(Constant::Int(0x7fff_ffff)), at);
        proof_decl! { let ghost (lo, hi) = (least, most); }
        let above = self.one_test(first, Op::Ge, least, As::Number, false);
        let below = self.one_test(second, Op::Le, most, As::Number, false);
        proof_decl! { let ghost (c0, c1) = (above, below); }
        let r = both(&self.s, above, below, at);
        proof! {
            assert forall|w: World, s: Scope, n: Value| #![trigger worth(w, *number, s, n)]
                worth(w, *number, s, n) && one_string(n) implies true_when(w, r, s, in_32_bits(w, n)) by {
                assert(worth(w, a, s, n));
                assert(worth(w, b, s, n));
                lemma_constant_worth(w, Constant::Int(-0x8000_0000i64), lo, s);
                lemma_constant_worth(w, Constant::Int(0x7fff_ffffi64), hi, s);
                let low = Value::Int(-0x8000_0000);
                let high = Value::Int(0x7fff_ffff);
                assert(one_string(low) && one_string(high));
                let ge = (compare(w.env, w.module.tokenizers, asking(means::Op::Ge, MeansCase::Exact, Some(As::Number)), n, low) is True) != false;
                let le = (compare(w.env, w.module.tokenizers, asking(means::Op::Le, MeansCase::Exact, Some(As::Number)), n, high) is True) != false;
                assert(true_when(w, c0, s, ge));
                assert(true_when(w, c1, s, le));
                assert(in_32_bits(w, n) == (ge && le));
            }
        }
        r
    }

    /// Whether a whole number is one that a specification's length holds.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, *text, s, v)]
                worth(w, *text, s, v) && (v is Str || v is Missing)
                    ==> true_when(w, r, s, v matches Value::Str(t) && taken(sh, t) is Some),
    )]
    fn is_taken(&self, text: &Term, sh: Numbered, at: ByteSpan) -> Predicate {
        let whole = self.is_whole(text, at);
        if !sh.short {
            proof! {
                assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, *text, s, v)]
                    worth(w, *text, s, v) && (v is Str || v is Missing)
                        implies true_when(w, whole, s, v matches Value::Str(t) && taken(sh, t) is Some) by {
                    assert((v matches Value::Str(t) && taken(sh, t) is Some) == (v matches Value::Str(t) && whole_text(t)));
                    assert(true_when(w, whole, s, v matches Value::Str(t) && whole_text(t)));
                }
            }
            return whole;
        }
        let copy = text.again();
        proof_decl! { let ghost same = copy; }
        let number = as_a(copy, Kind::Int, None);
        proof_decl! { let ghost read = number; }
        let range = self.in_range(&number, at);
        proof_decl! { let ghost (w0, c0) = (whole, range); }
        let r = both(&self.s, whole, range, at);
        proof! {
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, *text, s, v)]
                worth(w, *text, s, v) && (v is Str || v is Missing)
                    implies true_when(w, r, s, v matches Value::Str(t) && taken(sh, t) is Some) by {
                let n = number::cast(v, Kind::Int, None, Fraction::Cut);
                assert(worth(w, same, s, v));
                assert(worth(w, read, s, n));
                lemma_cast_number(v);
                assert(true_when(w, c0, s, in_32_bits(w, n)));
                let is_whole = v matches Value::Str(t) && whole_text(t);
                assert(true_when(w, w0, s, is_whole));
                let holds_it = is_whole && in_32_bits(w, n);
                assert(true_when(w, r, s, holds_it));
                if let Value::Str(t) = v {
                    if is_whole {
                        lemma_whole_cast(t);
                        lemma_in_32_bits(w, n->Int_0);
                    }
                    assert(holds_it == taken(sh, t) is Some);
                }
            }
        }
        r
    }

    /// A whole number as the specification writes it.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        requires
            sh.width matches Some(n) ==> n <= 0x7fff_ffff,
        ensures
            forall|w: World, s: Scope, n: int| #![trigger worth(w, *number, s, Value::Int(n))]
                worth(w, *number, s, Value::Int(n)) && fits(n) && holds(conversion_of(sh), n)
                    ==> worth(w, r, s, Value::Str(number_written(n, conversion_of(sh)))),
    )]
    fn whole_text_of(&self, number: &Term, sh: Numbered, at: ByteSpan) -> Term {
        let width = match sh.width {
            Some(w) if w > 0 => {
                #[expect(clippy::cast_possible_truncation, reason = "at most i32::MAX")]
                let w = w as u32;
                Some(w)
            }
            _ => None,
        };
        if sh.hex {
            return self.hex_text(number, sh, width, at);
        }
        let Some(width) = width else {
            let r = self.decimal_text(number, sh.comma, at);
            proof! {
                assert forall|w: World, s: Scope, n: int| #![trigger worth(w, *number, s, Value::Int(n))]
                    worth(w, *number, s, Value::Int(n)) && fits(n) && holds(conversion_of(sh), n)
                        implies worth(w, r, s, Value::Str(number_written(n, conversion_of(sh)))) by {
                    lemma_written_decimal(sh, n);
                }
            }
            return r;
        };
        if sh.comma {
            let full = self.decimal_text(number, true, at);
            let r = self.padded_text(&full, width, at);
            proof! {
                assert forall|w: World, s: Scope, n: int| #![trigger worth(w, *number, s, Value::Int(n))]
                    worth(w, *number, s, Value::Int(n)) && fits(n) && holds(conversion_of(sh), n)
                        implies worth(w, r, s, Value::Str(number_written(n, conversion_of(sh)))) by {
                    lemma_written_decimal(sh, n);
                    let (sign, digits) = sign_and_digits(n, true);
                    assert(worth(w, full, s, Value::Str(sign + digits)));
                    lemma_pieces(n, true);
                    assert(worth(w, r, s, Value::Str(padded(sign, digits, Some(width as nat)))));
                }
            }
            return r;
        }
        // The width counts the sign, and a module's the digits only.
        let plain = self.decimal_text(number, false, at);
        let below = self.begins(&plain, "-", at);
        let less = if width > 1 { width - 1 } else { 1 };
        let short = self.wide_text(number, less, at);
        let long = self.wide_text(number, width, at);
        proof_decl! { let ghost (c, a, b) = (below, short, long); }
        let r = chosen_if(below, short, long);
        proof! {
            reveal_strlit("-");
            assert forall|w: World, s: Scope, n: int| #![trigger worth(w, *number, s, Value::Int(n))]
                worth(w, *number, s, Value::Int(n)) && fits(n) && holds(conversion_of(sh), n)
                    implies worth(w, r, s, Value::Str(number_written(n, conversion_of(sh)))) by {
                assert("-"@ =~= seq!['-']);
                lemma_written_decimal(sh, n);
                let (sign, digits) = sign_and_digits(n, false);
                let p = Value::Str(sign + digits);
                assert(worth(w, plain, s, p));
                lemma_pieces(n, false);
                lemma_starts(sign + digits, '-');
                assert(true_when(w, c, s, n < 0)) by {
                    assert(text_is(p, means::Op::Prefix, "-"@) == (n < 0)) by {
                        reveal_with_fuel(one, 2);
                    }
                }
                let short_value = Value::Str(sign + module_padded(digits, less as nat));
                let long_value = Value::Str(sign + module_padded(digits, width as nat));
                assert(worth(w, a, s, short_value));
                assert(worth(w, b, s, long_value));
                lemma_padded_sides(sign, digits, width as nat);
                assert(worth(w, r, s, if n < 0 { short_value } else { long_value }));
            }
        }
        r
    }

    /// A whole number in base 16.
    #[verus_spec(r =>
        requires
            sh.hex,
            sh.width matches Some(n) ==> n <= 0x7fff_ffff,
            width matches Some(k) ==> sh.width == Some(k as usize) && k > 0,
            width is None ==> sh.width is None || sh.width == Some(0usize),
        ensures
            forall|w: World, s: Scope, n: int| #![trigger worth(w, *number, s, Value::Int(n))]
                worth(w, *number, s, Value::Int(n)) && fits(n) && holds(conversion_of(sh), n)
                    ==> worth(w, r, s, Value::Str(number_written(n, conversion_of(sh)))),
    )]
    fn hex_text(&self, number: &Term, sh: Numbered, width: Option<u32>, at: ByteSpan) -> Term {
        let negative = if sh.short {
            "complement_32"
        } else {
            "complement_64"
        };
        let case = if sh.upper { "upper" } else { "lower" };
        let copy = number.again();
        proof_decl! { let ghost same = copy; }
        let args = vec![copy];
        proof_decl! { let ghost given = args@; }
        let first = Term::call("format_number", args);
        proof_decl! { let ghost a = first.formal(); }
        let based = first.with("base", 16_u32);
        proof_decl! { let ghost b = based.formal(); }
        let signed_as = based.with("negative", negative);
        proof_decl! { let ghost c = signed_as.formal(); }
        let cased = signed_as.with("case", case);
        proof_decl! { let ghost d = cased.formal(); }
        let made = match width {
            Some(width) => cased.with("width", width),
            None => cased,
        };
        proof_decl! { let ghost cut = made; }
        let r = term(&self.s, made, at);
        proof! {
            let complement = if sh.short { Negative::Complement32 } else { Negative::Complement64 };
            let wide = match width { Some(k) => Some(k as nat), None => None };
            assert(given =~= seq![same]);
            lemma_hex_made(a, b, c, d, cut, given, sh.short, sh.upper, wide);
            let f = number_call(16, wide, sh.upper, false, complement);
            assert forall|w: World, s: Scope, n: int| #![trigger worth(w, *number, s, Value::Int(n))]
                worth(w, *number, s, Value::Int(n)) && fits(n) && holds(conversion_of(sh), n)
                    implies worth(w, r, s, Value::Str(number_written(n, conversion_of(sh)))) by {
                let values = seq![Value::Int(n)];
                assert(worth(w, same, s, Value::Int(n)));
                assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], s, values[i]) by {}
                lemma_number_out(w.env, f, n);
                lemma_hex_number(sh, n, wide, complement);
                lemma_call_worth(w, cut, f, given, s, values, Value::Str(number_written(n, conversion_of(sh))));
            }
        }
        r
    }

    /// A whole number in base 10 with its sign, grouped in thousands where asked.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, n: int| #![trigger worth(w, *number, s, Value::Int(n))]
                worth(w, *number, s, Value::Int(n)) ==> worth(w, r, s, Value::Str(sign_and_digits(n, comma).0 + sign_and_digits(n, comma).1)),
    )]
    fn decimal_text(&self, number: &Term, comma: bool, at: ByteSpan) -> Term {
        let copy = number.again();
        proof_decl! { let ghost same = copy; }
        let args = vec![copy];
        proof_decl! { let ghost given = args@; }
        let first = Term::call("format_number", args);
        proof_decl! { let ghost a = first.formal(); }
        let made = if comma {
            first.with("separator", ",")
        } else {
            first
        };
        proof_decl! { let ghost cut = made; }
        let r = term(&self.s, made, at);
        proof! {
            reveal_strlit(",");
            assert(","@ =~= seq![',']);
            assert(given =~= seq![same]);
            lemma_decimal_made(a, cut, given, comma);
            let f = number_call(10, None, false, comma, Negative::Sign);
            assert forall|w: World, s: Scope, n: int| #![trigger worth(w, *number, s, Value::Int(n))]
                worth(w, *number, s, Value::Int(n)) implies worth(w, r, s, Value::Str(sign_and_digits(n, comma).0 + sign_and_digits(n, comma).1)) by {
                let values = seq![Value::Int(n)];
                assert(worth(w, same, s, Value::Int(n)));
                assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], s, values[i]) by {}
                lemma_number_out(w.env, f, n);
                lemma_plain_number(n, comma);
                lemma_call_worth(w, cut, f, given, s, values, Value::Str(sign_and_digits(n, comma).0 + sign_and_digits(n, comma).1));
            }
        }
        r
    }

    /// A whole number in base 10 whose digits are padded to a width.
    #[verus_spec(r =>
        requires
            0 < width <= 0x7fff_ffff,
        ensures
            forall|w: World, s: Scope, n: int| #![trigger worth(w, *number, s, Value::Int(n))]
                worth(w, *number, s, Value::Int(n)) ==> worth(w, r, s, Value::Str(sign_and_digits(n, false).0 + module_padded(sign_and_digits(n, false).1, width as nat))),
    )]
    fn wide_text(&self, number: &Term, width: u32, at: ByteSpan) -> Term {
        let copy = number.again();
        proof_decl! { let ghost same = copy; }
        let args = vec![copy];
        proof_decl! { let ghost given = args@; }
        let first = Term::call("format_number", args);
        proof_decl! { let ghost a = first.formal(); }
        let made = first.with("width", width);
        proof_decl! { let ghost cut = made; }
        let r = term(&self.s, made, at);
        proof! {
            assert(given =~= seq![same]);
            lemma_wide_made(a, cut, given, width as nat);
            let f = number_call(10, Some(width as nat), false, false, Negative::Sign);
            assert forall|w: World, s: Scope, n: int| #![trigger worth(w, *number, s, Value::Int(n))]
                worth(w, *number, s, Value::Int(n)) implies worth(w, r, s, Value::Str(sign_and_digits(n, false).0 + module_padded(sign_and_digits(n, false).1, width as nat))) by {
                let values = seq![Value::Int(n)];
                assert(worth(w, same, s, Value::Int(n)));
                assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], s, values[i]) by {}
                lemma_number_out(w.env, f, n);
                lemma_wide_number(n, width as nat);
                lemma_call_worth(w, cut, f, given, s, values, Value::Str(sign_and_digits(n, false).0 + module_padded(sign_and_digits(n, false).1, width as nat)));
            }
        }
        r
    }

    /// A number's text padded with noughts after its sign, up to a width: the noughts of the
    /// width are written, as many as the text is long are left off, and the rest stands
    /// between the sign and the digits.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        requires
            0 < width <= 0x7fff_ffff,
        ensures
            forall|w: World, s: Scope, sign: Text, digits: Text| #![trigger worth(w, *full, s, Value::Str(sign + digits))]
                worth(w, *full, s, Value::Str(sign + digits)) && a_number_text(sign, digits)
                    ==> worth(w, r, s, Value::Str(padded(sign, digits, Some(width as nat)))),
    )]
    fn padded_text(&self, full: &Term, width: u32, at: ByteSpan) -> Term {
        proof! { reveal_strlit("-"); reveal_strlit(""); }
        // The noughts of the whole width.
        let zero = term(&self.s, Term::constant(Constant::Int(0)), at);
        proof_decl! { let ghost z = zero; }
        let noughts = self.noughts(&zero, width, at);
        // As long as the text.
        let copy = full.again();
        proof_decl! { let ghost same = copy; }
        let args = vec![copy];
        proof_decl! { let ghost measured = args@; }
        let first = Term::call("length", args);
        proof_decl! { let ghost la = first.formal(); }
        let made = first.with("unit", Unit::Char);
        proof_decl! { let ghost long = made; }
        let size = term(&self.s, made, at);
        proof_decl! { let ghost (k, sz) = (noughts, size); }
        // What of the noughts is left.
        let args = vec![noughts, size];
        proof_decl! { let ghost cut_of = args@; }
        let first = Term::call("substring", args);
        proof_decl! { let ghost sa = first.formal(); }
        let made = first.with("unit", Unit::Char);
        proof_decl! { let ghost rest = made; }
        let pad = term(&self.s, made, at);
        let pad_copy = pad.again();
        let digits = self.without_first(full, "-", at);
        let minus = term(&self.s, Term::text("-"), at);
        let whole = full.again();
        proof_decl! { let ghost (p0, p1, d0, m0, f0) = (pad, pad_copy, digits, minus, whole); }
        let args = vec![minus, pad, digits];
        proof_decl! { let ghost below_of = args@; }
        let negative = concat(args);
        let args = vec![pad_copy, whole];
        proof_decl! { let ghost above_of = args@; }
        let positive = concat(args);
        let below = self.begins(full, "-", at);
        proof_decl! { let ghost (c, a, b) = (below, negative, positive); }
        let r = chosen_if(below, negative, positive);
        proof! {
            assert(measured =~= seq![same]);
            lemma_length_made(la, long, measured);
            lemma_substring_node(sa, rest, cut_of);
            assert forall|w: World, s: Scope, sign: Text, digits: Text| #![trigger worth(w, *full, s, Value::Str(sign + digits))]
                worth(w, *full, s, Value::Str(sign + digits)) && a_number_text(sign, digits)
                    implies worth(w, r, s, Value::Str(padded(sign, digits, Some(width as nat)))) by {
                let t = sign + digits;
                let v = Value::Str(t);
                lemma_constant_worth(w, Constant::Int(0), z, s);
                let zeros = Seq::new(width as nat, |i: int| '0');
                assert(worth(w, k, s, Value::Str(zeros)));
                assert(worth(w, same, s, v));
                let measured_values = seq![v];
                assert forall|i: int| 0 <= i < measured.len() implies worth(w, #[trigger] measured[i], s, measured_values[i]) by {}
                lemma_length_out(w.env, t);
                lemma_call_worth(w, long, length_chars(), measured, s, measured_values, Value::Int(t.len() as int));
                assert(worth(w, sz, s, Value::Int(t.len() as int)));
                let pad_text = if t.len() <= zeros.len() { zeros.skip(t.len() as int) } else { Seq::empty() };
                let cut_values = seq![Value::Str(zeros), Value::Int(t.len() as int)];
                assert forall|i: int| 0 <= i < cut_of.len() implies worth(w, #[trigger] cut_of[i], s, cut_values[i]) by {}
                lemma_skip_out(w.env, Value::Str(zeros), t.len() as int);
                let f = means::Function::Substring { unit: means::Choice::Set(TextUnit::Char) };
                lemma_call_worth(w, rest, f, cut_of, s, cut_values, Value::Str(pad_text));
                assert(worth(w, p0, s, Value::Str(pad_text)));
                assert(worth(w, p1, s, Value::Str(pad_text)));
                assert("-"@ =~= seq!['-']);
                lemma_text_worth(w, m0, s, "-"@);
                assert(worth(w, d0, s, stripped(v, "-"@)));
                assert(worth(w, f0, s, v));
                lemma_starts(t, '-');
                assert(true_when(w, c, s, sign == seq!['-'])) by {
                    assert(text_is(v, means::Op::Prefix, "-"@) == (sign == seq!['-'])) by {
                        reveal_with_fuel(one, 2);
                    }
                }
                lemma_padded_from(sign, digits, width as nat);
                if sign == seq!['-'] {
                    lemma_unsigned_digits(digits);
                    assert(stripped(v, "-"@) == Value::Str(digits));
                    let values = seq![Value::Str(seq!['-']), Value::Str(pad_text), Value::Str(digits)];
                    assert(all_worth(w, below_of, s, values));
                    lemma_three_together(seq!['-'], pad_text, digits);
                    assert(worth(w, a, s, together(values, Seq::empty())));
                } else {
                    assert(sign =~= Seq::<char>::empty());
                    assert(t =~= digits);
                    let values = seq![Value::Str(pad_text), v];
                    assert(all_worth(w, above_of, s, values));
                    lemma_two_together(pad_text, t);
                    assert(worth(w, b, s, together(values, Seq::empty())));
                }
            }
        }
        r
    }

    /// The noughts of a width.
    #[verus_spec(r =>
        requires
            0 < width <= 0x7fff_ffff,
        ensures
            forall|w: World, s: Scope| #![trigger worth(w, *zero, s, Value::Int(0))]
                worth(w, *zero, s, Value::Int(0)) ==> worth(w, r, s, Value::Str(Seq::new(width as nat, |i: int| '0'))),
    )]
    fn noughts(&self, zero: &Term, width: u32, at: ByteSpan) -> Term {
        let r = self.wide_text(zero, width, at);
        proof! {
            assert forall|w: World, s: Scope| #![trigger worth(w, *zero, s, Value::Int(0))]
                worth(w, *zero, s, Value::Int(0)) implies worth(w, r, s, Value::Str(Seq::new(width as nat, |i: int| '0'))) by {
                lemma_noughts(width as nat);
                assert(worth(w, r, s, Value::Str(sign_and_digits(0, false).0 + module_padded(sign_and_digits(0, false).1, width as nat))));
            }
        }
        r
    }

    /// A field as a specification of a whole number writes it, `missing` where the value
    /// is none, and whether nothing is said of it.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        requires
            sh.width matches Some(n) ==> n <= 0x7fff_ffff,
        ensures
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, *read, s, v)]
                worth(w, *read, s, v) && one_string(v) ==> worth(w, r.0, s, number_value(sh, v)) && true_when(w, r.1, s, number_unsaid(sh, v)),
    )]
    pub(super) fn number_shown(
        &self,
        read: &Term,
        sh: Numbered,
        at: ByteSpan,
    ) -> (Term, Predicate) {
        let copy = read.again();
        proof_decl! { let ghost same = copy; }
        let text = as_a(copy, Kind::Str, None);
        proof_decl! { let ghost spelled = text; }
        let written = self.is_taken(&text, sh, at);
        let written_again = self.is_taken(&text, sh, at);
        let numeric = self.reads_as_number(&text, at);
        let second = text.again();
        proof_decl! { let ghost also = second; }
        let number = as_a(second, Kind::Int, None);
        proof_decl! { let ghost counted = number; }
        let shown = self.whole_text_of(&number, sh, at);
        let nothing = term(&self.s, Term::constant(Constant::Missing), at);
        proof_decl! { let ghost (c0, c1, c2, so, no) = (written, written_again, numeric, shown, nothing); }
        let made = chosen_if(written, shown, nothing);
        let unwritten = not(&self.s, written_again, at);
        proof_decl! { let ghost u0 = unwritten; }
        let unsaid = both(&self.s, numeric, unwritten, at);
        proof! {
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, *read, s, v)]
                worth(w, *read, s, v) && one_string(v) implies worth(w, made, s, number_value(sh, v)) && true_when(w, unsaid, s, number_unsaid(sh, v)) by {
                let t = number::cast(v, Kind::Str, None, Fraction::Cut);
                assert(worth(w, same, s, v));
                assert(worth(w, spelled, s, t));
                assert(one(v) == v) by {
                    reveal_with_fuel(one, 2);
                }
                assert(t == match as_text(v) { Some(of) => Value::Str(of), None => Value::Missing });
                let is = t matches Value::Str(of) && taken(sh, of) is Some;
                assert(true_when(w, c0, s, is));
                assert(true_when(w, c1, s, is));
                let number_holds = t matches Value::Str(of) && is_number(of);
                assert(true_when(w, c2, s, number_holds));
                assert(true_when(w, u0, s, !is));
                assert(true_when(w, unsaid, s, number_holds && !is));
                assert((number_holds && !is) == number_unsaid(sh, v));
                lemma_constant_worth(w, Constant::Missing, no, s);
                if is {
                    let of = t->Str_0;
                    lemma_taken_cast(sh, of);
                    let k = taken(sh, of)->0;
                    assert(worth(w, also, s, t));
                    assert(worth(w, counted, s, Value::Int(k)));
                    assert(worth(w, so, s, Value::Str(number_written(k, conversion_of(sh)))));
                    assert(worth(w, made, s, number_value(sh, v)));
                } else {
                    assert(number_value(sh, v) == Value::Missing);
                    assert(worth(w, made, s, Value::Missing));
                }
            }
        }
        (made, unsaid)
    }
}
