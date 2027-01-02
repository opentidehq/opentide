//! What is written reads back: `read_json` of `json_text` of a value is that
//! value (specs/mir.md, M2).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::is_finite;
#[cfg(verus_keep_ghost)]
use crate::grammar::*;
#[cfg(verus_keep_ghost)]
use crate::json::*;
#[cfg(verus_keep_ghost)]
use crate::text::{decimal, digit, digits_value, int_text, joined, leading, read_real};
use crate::value::Text;

verus! {

/// Whether every `real` in a value reads back as itself ([`reads_back`]).
#[verifier::opaque]
pub open spec fn legible(j: Json) -> bool
    decreases j,
{
    match j {
        Json::Real(bits) => crate::number::is_finite(bits) && reads_back(bits),
        Json::List(of) => forall|i: int| 0 <= i < of.len() ==> legible(#[trigger] of[i]),
        Json::Object(of) => forall|i: int| 0 <= i < of.len() ==> legible((#[trigger] of[i]).1),
        _ => true,
    }
}

/// What a legible value holds is.
proof fn lemma_held(j: Json, i: int)
    requires
        legible(j),
    ensures
        j matches Json::Real(bits) ==> crate::number::is_finite(bits) && reads_back(bits),
        j matches Json::List(of) ==> 0 <= i < of.len() ==> legible(of[i]),
        j matches Json::Object(of) ==> 0 <= i < of.len() ==> legible(of[i].1),
{
    reveal(legible);
}

/// Whether a text can follow a value: it is over, or goes on with what stands
/// between two values or closes them.
pub open spec fn follows(rest: Text) -> bool {
    rest.len() == 0 || rest[0] == ',' || rest[0] == ']' || rest[0] == '}'
}

/// A `\` and what stands after it.
proof fn lemma_escape(s: Text, c: char, long: nat, rest: Text)
    requires
        s.len() > 0,
        s[0] == '\\',
        escape(s.skip(1)) == Some((c, long)),
        long + 1 <= s.len(),
        s.skip(long as int + 1) == rest,
    ensures
        string_rest(s) == match string_rest(rest) {
            Some((after, left)) => Some((seq![c] + after, left)),
            None => None,
        },
{
}

/// The escape of a character is read as it.
proof fn lemma_escaped(c: char, rest: Text)
    ensures
        string_rest(escaped(c) + rest) == match string_rest(rest) {
            Some((after, left)) => Some((seq![c] + after, left)),
            None => None,
        },
{
    let s = escaped(c) + rest;
    if escaped(c).len() == 1 {
        assert(s.skip(1) =~= rest);
    } else if escaped(c).len() == 2 {
        assert(s.skip(2) =~= rest);
        assert(s.skip(1)[0] == escaped(c)[1]);
        lemma_escape(s, c, 1, rest);
    } else {
        lemma_low(c, rest);
    }
}

/// A character below the space that has no letter of its own.
proof fn lemma_low(c: char, rest: Text)
    requires
        (c as u32) < 0x20,
        escaped(c) == seq!['\\', 'u', '0', '0', hex(c as int / 16), hex(c as int % 16)],
    ensures
        string_rest(escaped(c) + rest) == match string_rest(rest) {
            Some((after, left)) => Some((seq![c] + after, left)),
            None => None,
        },
{
    hide(string_rest);
    let s = escaped(c) + rest;
    let n = c as int;
    let digits = s.skip(1).skip(1);
    assert(digits[0] == '0' && digits[1] == '0' && digits[2] == hex(n / 16) && digits[3] == hex(
        n % 16,
    ));
    lemma_hex(n / 16);
    lemma_hex(n % 16);
    assert(four(digits) == Some(n as nat));
    assert(n as u32 as char == c);
    assert(s.skip(1)[0] == 'u');
    assert(s.skip(6) =~= rest);
    lemma_escape(s, c, 5, rest);
}

/// A hexadecimal digit is read as its number.
proof fn lemma_hex(n: int)
    requires
        0 <= n < 16,
    ensures
        hex_value(hex(n)) == Some(n as nat),
{
}

/// A string reads back, whatever follows it.
pub proof fn lemma_quoted(s: Text, rest: Text)
    ensures
        string_rest(s.map_values(|c: char| escaped(c)).flatten() + seq!['"'] + rest) == Some(
            (s, rest),
        ),
        quoted(s) + rest == seq!['"'] + (s.map_values(|c: char| escaped(c)).flatten() + seq!['"']
            + rest),
    decreases s.len(),
{
    let all = s.map_values(|c: char| escaped(c));
    let end = seq!['"'] + rest;
    assert(quoted(s) + rest =~= seq!['"'] + (all.flatten() + seq!['"'] + rest));
    assert(all.flatten() + seq!['"'] + rest =~= all.flatten() + end);
    if s.len() == 0 {
        assert(all.flatten() + end =~= end);
        assert(end.skip(1) =~= rest);
        assert(s =~= Seq::<char>::empty());
    } else {
        let later = s.skip(1);
        let others = later.map_values(|c: char| escaped(c));
        assert(all.drop_first() =~= others);
        assert(all.flatten() == all.first() + others.flatten());
        assert(all.flatten() + end =~= escaped(s[0]) + (others.flatten() + seq!['"'] + rest));
        lemma_quoted(later, rest);
        lemma_escaped(s[0], others.flatten() + seq!['"'] + rest);
        assert(seq![s[0]] + later =~= s);
    }
}

/// The digits of a number are digits, write it, and start with no 0 before
/// others.
pub proof fn lemma_decimal(n: nat)
    ensures
        decimal(n).len() > 0,
        forall|i: int|
            0 <= i < decimal(n).len() ==> '0' <= #[trigger] decimal(n)[i] && decimal(n)[i] <= '9',
        digits_value(decimal(n)) == n,
        decimal(n)[0] == '0' ==> n == 0 && decimal(n).len() == 1,
    decreases n,
{
    let last = digit((n % 10) as int);
    assert(last as nat == 48 + n % 10);
    if n < 10 {
        assert(decimal(n).drop_last() =~= Seq::empty());
        assert(digits_value(Seq::<char>::empty()) == 0);
    } else {
        lemma_decimal(n / 10);
        assert(decimal(n).drop_last() =~= decimal(n / 10));
    }
}

/// As many digits stand at the start of a text as stand before what is none.
proof fn lemma_leading(of: Text, rest: Text)
    requires
        forall|i: int| 0 <= i < of.len() ==> '0' <= #[trigger] of[i] && of[i] <= '9',
        rest.len() > 0 ==> !('0' <= rest[0] && rest[0] <= '9'),
    ensures
        leading(of + rest) == of.len(),
    decreases of.len(),
{
    if of.len() > 0 {
        let later = of.skip(1);
        assert((of + rest).skip(1) =~= later + rest);
        assert forall|i: int| 0 <= i < later.len() implies '0' <= #[trigger] later[i] && later[i]
            <= '9' by {
            assert(later[i] == of[i + 1]);
        }
        assert((of + rest)[0] == of[0]);
        lemma_leading(later, rest);
    } else {
        assert(of + rest =~= rest);
    }
}

/// A whole number reads back.
proof fn lemma_int(n: int, rest: Text)
    requires
        follows(rest),
    ensures
        number(int_text(n) + rest) == Some((Json::Int(n), rest)),
{
    let size = if n < 0 {
        (-n) as nat
    } else {
        n as nat
    };
    let sign: int = if n < 0 {
        1
    } else {
        0
    };
    let s = int_text(n) + rest;
    let of = decimal(size);
    lemma_decimal(size);
    lemma_leading(of, rest);
    assert(s.skip(sign) =~= of + rest);
    assert(s[sign] == of[0]);
    let point = sign + of.len();
    assert(s.skip(point as int) =~= rest);
    assert(s.subrange(sign, point as int) =~= of);
}

/// Whether a text is digits, one at least.
spec fn are_digits(of: Text) -> bool {
    of.len() > 0 && forall|i: int| 0 <= i < of.len() ==> '0' <= #[trigger] of[i] && of[i] <= '9'
}

/// The parts of a number with a fraction, an exponent or both: `minus` its
/// sign or nothing, `whole` its first digits, `decimals` those after the point
/// or none, `power` those of the exponent or none, after its sign.
spec fn parted(minus: bool, whole: Text, decimals: Text, sign: char, power: Text) -> Text {
    let start = if minus {
        seq!['-']
    } else {
        Seq::empty()
    };
    let fraction = if decimals.len() > 0 {
        seq!['.'] + decimals
    } else {
        Seq::empty()
    };
    let end = if power.len() > 0 {
        seq!['e', sign] + power
    } else {
        Seq::empty()
    };
    start + whole + fraction + end
}

/// A number whose parts are where they are said to be.
proof fn lemma_number_is(s: Text, from: int, point: int, after: int, long: int)
    requires
        0 <= from < point <= after <= long <= s.len(),
        from == if s[0] == '-' {
            1int
        } else {
            0int
        },
        leading(s.skip(from)) == point - from,
        s[from] == '0' ==> point == from + 1,
        after > point ==> s[point] == '.' && leading(s.skip(point + 1)) == after - point - 1
            && after > point + 1,
        after == point ==> point < s.len() && s[point] != '.',
        exponent(s.skip(after)) == long - after,
        long > point,
        crate::number::is_finite(read_real(s.take(long))),
    ensures
        number(s) == Some((Json::Real(read_real(s.take(long))), s.skip(long))),
{
}

/// Where the parts of a number are in its text.
proof fn lemma_places(
    start: Text,
    whole: Text,
    fraction: Text,
    decimals: Text,
    end: Text,
    rest: Text,
)
    requires
        whole.len() > 0,
        decimals.len() > 0 ==> fraction == seq!['.'] + decimals,
    ensures
        ({
            let t = start + whole + fraction + end;
            let s = t + rest;
            let point = start.len() + whole.len();
            &&& s.skip(start.len() as int) == whole + (fraction + (end + rest))
            &&& s[start.len() as int] == whole[0]
            &&& s.skip(point as int) == fraction + (end + rest)
            &&& decimals.len() > 0 ==> s.skip(point as int + 1) == decimals + (end + rest)
            &&& s.skip((point + fraction.len()) as int) == end + rest
            &&& s.skip(t.len() as int) == rest
            &&& s.take(t.len() as int) == t
        }),
{
    let t = start + whole + fraction + end;
    let s = t + rest;
    let point = (start.len() + whole.len()) as int;
    assert(s.skip(start.len() as int) =~= whole + (fraction + (end + rest)));
    assert(s.skip(point) =~= fraction + (end + rest));
    if decimals.len() > 0 {
        assert(s.skip(point + 1) =~= decimals + (end + rest));
    }
    assert(s.skip(point + fraction.len()) =~= end + rest);
    assert(s.skip(t.len() as int) =~= rest);
    assert(s.take(t.len() as int) =~= t);
}

/// Such a number reads as the double that its text is nearest to.
#[verifier::spinoff_prover]
proof fn lemma_parted(minus: bool, whole: Text, decimals: Text, sign: char, power: Text, rest: Text)
    requires
        are_digits(whole),
        whole[0] == '0' ==> whole.len() == 1,
        decimals.len() > 0 ==> are_digits(decimals),
        power.len() > 0 ==> are_digits(power) && (sign == '+' || sign == '-'),
        decimals.len() > 0 || power.len() > 0,
        follows(rest),
        crate::number::is_finite(read_real(parted(minus, whole, decimals, sign, power))),
    ensures
        number(parted(minus, whole, decimals, sign, power) + rest) == Some(
            (Json::Real(read_real(parted(minus, whole, decimals, sign, power))), rest),
        ),
{
    hide(number);
    hide(leading);
    hide(exponent);
    hide(crate::number::is_finite);
    let t = parted(minus, whole, decimals, sign, power);
    let s = t + rest;
    let start = if minus {
        seq!['-']
    } else {
        Seq::empty()
    };
    let fraction = if decimals.len() > 0 {
        seq!['.'] + decimals
    } else {
        Seq::empty()
    };
    let end = if power.len() > 0 {
        seq!['e', sign] + power
    } else {
        Seq::empty()
    };
    let from = start.len() as int;
    let point = from + whole.len();
    let after = point + fraction.len();
    let tail = end + rest;
    lemma_places(start, whole, fraction, decimals, end, rest);
    lemma_power(sign, power, rest);
    lemma_tail(end, rest);
    lemma_tail(fraction, tail);
    lemma_leading(whole, fraction + tail);
    if decimals.len() > 0 {
        lemma_leading(decimals, tail);
    }
    assert(s[point] == s.skip(point)[0]);
    assert(from == if s[0] == '-' {
        1int
    } else {
        0int
    });
    lemma_number_is(s, from, point, after, t.len() as int);
}

/// The start of two texts in one.
proof fn lemma_tail(a: Text, b: Text)
    ensures
        a.len() > 0 ==> (a + b)[0] == a[0],
        a.len() == 0 ==> a + b == b,
{
    if a.len() == 0 {
        assert(a + b =~= b);
    }
}

/// How long an exponent is, or none.
proof fn lemma_power(sign: char, power: Text, rest: Text)
    requires
        power.len() > 0 ==> are_digits(power) && (sign == '+' || sign == '-'),
        follows(rest),
    ensures
        ({
            let end = if power.len() > 0 {
                seq!['e', sign] + power
            } else {
                Seq::empty()
            };
            exponent(end + rest) == end.len()
        }),
{
    if power.len() > 0 {
        let e = seq!['e', sign] + power + rest;
        assert(e[0] == 'e' && e[1] == sign);
        assert(e.skip(2) =~= power + rest);
        lemma_leading(power, rest);
    } else {
        assert(Seq::<char>::empty() + rest =~= rest);
    }
}

/// The digits of a `real` with a point among them are the parts of a number.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn lemma_laid_out(minus: bool, digits: Text, point: int) -> (r: (Text, Text, char, Text))
    requires
        are_digits(digits),
        digits[0] == '0' ==> digits.len() == 1 && point == 1,
    ensures
        ({
            let start = if minus {
                seq!['-']
            } else {
                Seq::empty()
            };
            start + laid_out(digits, point) == parted(minus, r.0, r.1, r.2, r.3)
        }),
        are_digits(r.0),
        r.0[0] == '0' ==> r.0.len() == 1,
        r.1.len() > 0 ==> are_digits(r.1),
        r.3.len() > 0 ==> are_digits(r.3) && (r.2 == '+' || r.2 == '-'),
        r.1.len() > 0 || r.3.len() > 0,
{
    let many = digits.len() as int;
    let none = Seq::<char>::empty();
    let start = if minus {
        seq!['-']
    } else {
        Seq::empty()
    };
    if many <= point <= 21 {
        let r = (digits + zeros(point - many), seq!['0'], '+', none);
        assert(start + laid_out(digits, point) =~= parted(minus, r.0, r.1, r.2, r.3));
        r
    } else if 0 < point <= 21 {
        let r = (digits.take(point), digits.skip(point), '+', none);
        assert(start + laid_out(digits, point) =~= parted(minus, r.0, r.1, r.2, r.3));
        r
    } else if -6 < point <= 0 {
        let r = (seq!['0'], zeros(-point) + digits, '+', none);
        assert(start + laid_out(digits, point) =~= parted(minus, r.0, r.1, r.2, r.3));
        r
    } else {
        let sign = if point > 0 {
            '+'
        } else {
            '-'
        };
        let power = (if point > 0 {
            point - 1
        } else {
            1 - point
        }) as nat;
        lemma_decimal(power);
        let r = (digits.take(1), digits.skip(1), sign, decimal(power));
        assert(digits.take(1) + digits.skip(1) =~= digits);
        assert(many == 1 ==> digits.take(1) =~= digits);
        assert(start + laid_out(digits, point) =~= parted(minus, r.0, r.1, r.2, r.3));
        r
    }
}

/// A `real` reads back.
pub proof fn lemma_real(bits: u64, rest: Text)
    requires
        crate::number::is_finite(bits),
        reads_back(bits),
        follows(rest),
    ensures
        number(real_json(bits) + rest) == Some((Json::Real(bits), rest)),
        real_json(bits).len() > 0,
        real_json(bits)[0] == '-' || '0' <= real_json(bits)[0] && real_json(bits)[0] <= '9',
{
    hide(number);
    hide(laid_out);
    hide(crate::number::is_finite);
    let minus = bits >= 0x8000_0000_0000_0000;
    let r = lemma_laid_out(minus, shortest_digits(bits), shortest_point(bits));
    let digits = laid_out(shortest_digits(bits), shortest_point(bits));
    assert(!minus ==> Seq::<char>::empty() + digits =~= digits);
    assert(real_json(bits) == parted(minus, r.0, r.1, r.2, r.3));
    lemma_parted(minus, r.0, r.1, r.2, r.3, rest);
    let t = parted(minus, r.0, r.1, r.2, r.3);
    assert(t[0] == if minus {
        '-'
    } else {
        r.0[0]
    });
}

/// The first of some texts, a `,`, and the others.
proof fn lemma_joined(of: Seq<Text>)
    requires
        of.len() > 1,
    ensures
        joined(of, seq![',']) == of[0] + seq![','] + joined(of.skip(1), seq![',']),
    decreases of.len(),
{
    let by = seq![','];
    let later = of.skip(1);
    if of.len() == 2 {
        assert(joined(of.drop_last(), by) == of[0]) by {
            assert(of.drop_last().len() == 1);
        }
        assert(joined(later, by) == of[1]);
        assert(joined(of, by) =~= of[0] + by + joined(later, by));
    } else {
        lemma_joined(of.drop_last());
        assert(of.drop_last().skip(1) =~= later.drop_last());
        assert(joined(of, by) =~= of[0] + by + joined(later, by));
    }
}

/// How a value starts: with no white space, nor what closes a list or an
/// object.
spec fn starts_well(s: Text) -> bool {
    s.len() > 0 && s[0] != ' ' && s[0] != '\t' && s[0] != '\n' && s[0] != '\r' && s[0] != ']'
        && s[0] != '}'
}

/// A value reads back, whatever follows it.
proof fn lemma_value_back(j: Json, rest: Text)
    requires
        legible(j),
        follows(rest),
    ensures
        value(json_text(j) + rest) == Some((j, rest)),
        starts_well(json_text(j)),
    decreases j, 1nat,
{
    lemma_held(j, 0);
    let s = json_text(j) + rest;
    match j {
        Json::Null => {
            reveal_strlit("null");
            assert(s.take(4) =~= "null"@);
            assert(s.skip(4) =~= rest);
            assert(unspaced(s) == s);
        },
        Json::Bool(b) => {
            reveal_strlit("null");
            reveal_strlit("true");
            reveal_strlit("false");
            if b {
                assert(s.take(4) =~= "true"@);
                assert(s.take(4)[0] != "null"@[0]);
                assert(s.skip(4) =~= rest);
            } else {
                assert(s.take(5) =~= "false"@);
                assert(s.take(4)[0] != "null"@[0]);
                assert(s.take(4)[0] != "true"@[0]);
                assert(s.skip(5) =~= rest);
            }
            assert(unspaced(s) == s);
        },
        Json::Int(n) => {
            lemma_int(n, rest);
            lemma_decimal(
                if n < 0 {
                    (-n) as nat
                } else {
                    n as nat
                },
            );
            lemma_plain_number(s);
        },
        Json::Real(bits) => {
            lemma_real(bits, rest);
            lemma_plain_number(s);
        },
        Json::Str(text) => {
            lemma_quoted(text, rest);
            let inner = text.map_values(|c: char| escaped(c)).flatten() + seq!['"'] + rest;
            assert(s.skip(1) =~= inner);
            assert(unspaced(s) == s);
        },
        Json::List(of) => lemma_list_back(of, rest),
        Json::Object(of) => lemma_object_back(of, rest),
    }
}

/// A text that starts as a number is read as one.
proof fn lemma_plain_number(s: Text)
    requires
        s.len() > 0,
        s[0] == '-' || '0' <= s[0] && s[0] <= '9',
    ensures
        value(s) == number(s),
{
    reveal_strlit("null");
    reveal_strlit("true");
    reveal_strlit("false");
    assert(unspaced(s) == s);
    assert(!starts(s, "null"@)) by {
        if starts(s, "null"@) {
            assert(s.take(4)[0] == s[0]);
        }
    }
    assert(!starts(s, "true"@)) by {
        if starts(s, "true"@) {
            assert(s.take(4)[0] == s[0]);
        }
    }
    assert(!starts(s, "false"@)) by {
        if starts(s, "false"@) {
            assert(s.take(5)[0] == s[0]);
        }
    }
}

/// A list does.
#[verifier::spinoff_prover]
proof fn lemma_list_back(of: Seq<Json>, rest: Text)
    requires
        legible(Json::List(of)),
        follows(rest),
    ensures
        value(json_text(Json::List(of)) + rest) == Some((Json::List(of), rest)),
        starts_well(json_text(Json::List(of))),
    decreases of, 1nat,
{
    let s = json_text(Json::List(of)) + rest;
    let inner = joined(item_texts(of), seq![',']) + seq![']'] + rest;
    assert(s =~= seq!['['] + inner);
    assert(s.skip(1) =~= inner);
    assert(unspaced(s) == s);
    if of.len() == 0 {
        assert(inner =~= seq![']'] + rest);
        assert(unspaced(inner) == inner);
        assert(inner.take(1) =~= seq![']']);
        assert(inner.skip(1) =~= rest);
        assert(of =~= Seq::empty());
    } else {
        lemma_items_back(of, of, rest);
        assert(unspaced(inner) == inner);
        assert(!starts(inner, seq![']'])) by {
            if starts(inner, seq![']']) {
                assert(inner.take(1)[0] == ']');
            }
        }
    }
}

/// And an object.
#[verifier::spinoff_prover]
proof fn lemma_object_back(of: Seq<(Text, Json)>, rest: Text)
    requires
        legible(Json::Object(of)),
        follows(rest),
    ensures
        value(json_text(Json::Object(of)) + rest) == Some((Json::Object(of), rest)),
        starts_well(json_text(Json::Object(of))),
    decreases of, 1nat,
{
    let s = json_text(Json::Object(of)) + rest;
    let inner = joined(member_texts(of), seq![',']) + seq!['}'] + rest;
    assert(s =~= seq!['{'] + inner);
    assert(s.skip(1) =~= inner);
    assert(unspaced(s) == s);
    if of.len() == 0 {
        assert(inner =~= seq!['}'] + rest);
        assert(unspaced(inner) == inner);
        assert(inner.take(1) =~= seq!['}']);
        assert(inner.skip(1) =~= rest);
        assert(of =~= Seq::empty());
    } else {
        lemma_members_back(of, of, rest);
        assert(unspaced(inner) == inner);
        assert(!starts(inner, seq!['}'])) by {
            if starts(inner, seq!['}']) {
                assert(inner.take(1)[0] == '}');
            }
        }
    }
}

/// A list's last value.
proof fn lemma_last_item(s: Text, j: Json, rest: Text)
    requires
        value(s) == Some((j, seq![']'] + rest)),
    ensures
        items(s) == Some((seq![j], rest)),
{
    let after = seq![']'] + rest;
    assert(unspaced(after) == after);
    assert(after.take(1) =~= seq![']']);
    assert(after.skip(1) =~= rest);
}

/// One with others after it.
proof fn lemma_more_items(s: Text, j: Json, others: Text, left: Seq<Json>, rest: Text)
    requires
        value(s) == Some((j, seq![','] + others)),
        items(others) == Some((left, rest)),
    ensures
        items(s) == Some((seq![j] + left, rest)),
{
    let after = seq![','] + others;
    lemma_value(s);
    assert(unspaced(after) == after);
    assert(after.take(1) =~= seq![',']);
    assert(after.take(1)[0] != seq![']'][0]);
    assert(after.skip(1) =~= others);
}

/// The name of a member and its value: `inner` is what follows its first `"`.
#[verifier::spinoff_prover]
proof fn lemma_one_member(inner: Text, name: Text, body: Text, j: Json, after: Text, rest: Text)
    requires
        string_rest(inner) == Some((name, seq![':'] + body)),
        value(body) == Some((j, after)),
        inner.len() >= body.len(),
    ensures
        after == seq!['}'] + rest ==> members(seq!['"'] + inner) == Some((seq![(name, j)], rest)),
        forall|others: Text|
            after == seq![','] + others && #[trigger] members(others) is Some ==> members(
                seq!['"'] + inner,
            ) == Some((seq![(name, j)] + (members(others)->0).0, (members(others)->0).1)),
{
    let s = seq!['"'] + inner;
    let colon = seq![':'] + body;
    assert(unspaced(s) == s);
    assert(s.take(1) =~= seq!['"']);
    assert(s.skip(1) =~= inner);
    assert(unspaced(colon) == colon);
    assert(colon.take(1) =~= seq![':']);
    assert(colon.skip(1) =~= body);
    lemma_value(body);
    if after == seq!['}'] + rest {
        assert(unspaced(after) == after);
        assert(after.take(1) =~= seq!['}']);
        assert(after.skip(1) =~= rest);
    }
    assert forall|others: Text|
        after == seq![','] + others && #[trigger] members(others) is Some implies members(s)
        == Some((seq![(name, j)] + (members(others)->0).0, (members(others)->0).1)) by {
        assert(unspaced(after) == after);
        assert(after.take(1) =~= seq![',']);
        assert(after.take(1)[0] != seq!['}'][0]);
        assert(after.skip(1) =~= others);
    }
}

/// The last values of a list read back.
#[verifier::spinoff_prover]
proof fn lemma_items_back(all: Seq<Json>, of: Seq<Json>, rest: Text)
    requires
        legible(Json::List(all)),
        0 < of.len() <= all.len(),
        of =~= all.skip(all.len() - of.len()),
        follows(rest),
    ensures
        items(joined(item_texts(of), seq![',']) + seq![']'] + rest) == Some((of, rest)),
        starts_well(joined(item_texts(of), seq![','])),
    decreases all, 0nat, of.len(),
{
    hide(value);
    hide(items);
    hide(members);
    let at = all.len() - of.len();
    assert(of[0] == all[at]);
    lemma_held(Json::List(all), at);
    let texts = item_texts(of);
    assert(texts[0] == json_text(of[0]));
    let s = joined(texts, seq![',']) + seq![']'] + rest;
    if of.len() == 1 {
        let after = seq![']'] + rest;
        assert(s =~= json_text(of[0]) + after);
        lemma_value_back(of[0], after);
        lemma_last_item(s, of[0], rest);
        assert(of =~= seq![of[0]]);
    } else {
        let later = of.skip(1);
        assert(later =~= all.skip(all.len() - later.len()));
        assert(texts.skip(1) =~= item_texts(later));
        lemma_joined(texts);
        let others = joined(item_texts(later), seq![',']) + seq![']'] + rest;
        let after = seq![','] + others;
        assert(s =~= json_text(of[0]) + after);
        lemma_value_back(of[0], after);
        lemma_items_back(all, later, rest);
        lemma_more_items(s, of[0], others, later, rest);
        assert(seq![of[0]] + later =~= of);
    }
}

/// The last members of an object do.
#[verifier::spinoff_prover]
proof fn lemma_members_back(all: Seq<(Text, Json)>, of: Seq<(Text, Json)>, rest: Text)
    requires
        legible(Json::Object(all)),
        0 < of.len() <= all.len(),
        of =~= all.skip(all.len() - of.len()),
        follows(rest),
    ensures
        members(joined(member_texts(of), seq![',']) + seq!['}'] + rest) == Some((of, rest)),
        starts_well(joined(member_texts(of), seq![','])),
    decreases all, 0nat, of.len(),
{
    hide(value);
    hide(items);
    hide(members);
    hide(string_rest);
    let at = all.len() - of.len();
    assert(of[0] == all[at]);
    lemma_held(Json::Object(all), at);
    let texts = member_texts(of);
    let (name, v) = of[0];
    let own = quoted(name) + seq![':'] + json_text(v);
    assert(texts[0] == own);
    let s = joined(texts, seq![',']) + seq!['}'] + rest;
    let later = of.skip(1);
    let others = joined(member_texts(later), seq![',']) + seq!['}'] + rest;
    let after = if of.len() == 1 {
        seq!['}'] + rest
    } else {
        seq![','] + others
    };
    if of.len() == 1 {
        assert(s =~= own + after);
        assert(joined(texts, seq![',']) == own);
    } else {
        assert(texts.skip(1) =~= member_texts(later));
        lemma_joined(texts);
        assert(s =~= own + after);
    }
    let body = json_text(v) + after;
    let colon = seq![':'] + body;
    assert(own + after =~= quoted(name) + colon);
    lemma_quoted(name, colon);
    let inner = name.map_values(|c: char| escaped(c)).flatten() + seq!['"'] + colon;
    lemma_value_back(v, after);
    lemma_one_member(inner, name, body, v, after, rest);
    assert(quoted(name)[0] == '"');
    if of.len() == 1 {
        assert(of =~= seq![(name, v)]);
    } else {
        assert(later =~= all.skip(all.len() - later.len()));
        lemma_members_back(all, later, rest);
        assert(seq![(name, v)] + later =~= of);
    }
}

/// What is written reads back.
pub proof fn lemma_reads_back(j: Json)
    requires
        legible(j),
    ensures
        read_json(json_text(j)) == Some(j),
{
    lemma_value_back(j, Seq::empty());
    assert(json_text(j) + Seq::<char>::empty() =~= json_text(j));
}

/// Every `real` that a text writes is a number.
pub proof fn lemma_read_is_finite(s: Text)
    ensures
        read_json(s) matches Some(j) ==> is_finite(j),
{
    lemma_value_finite(s);
}

/// The same for the value at its start.
proof fn lemma_value_finite(s: Text)
    ensures
        value(s) matches Some((j, _)) ==> is_finite(j),
    decreases s.len(), 2nat,
{
    reveal(is_finite);
    lemma_unspaced(s);
    let t = unspaced(s);
    if t.len() > 0 {
        let inner = unspaced(t.skip(1));
        lemma_unspaced(t.skip(1));
        if t[0] == '[' {
            lemma_items_finite(inner);
        } else if t[0] == '{' {
            lemma_members_finite(inner);
        }
    }
}

/// For the values of a list.
proof fn lemma_items_finite(s: Text)
    ensures
        items(s) matches Some((of, _)) ==> forall|i: int|
            0 <= i < of.len() ==> is_finite(#[trigger] of[i]),
    decreases s.len(), 3nat,
{
    lemma_value_finite(s);
    lemma_value(s);
    if let Some((_, rest)) = value(s) {
        lemma_unspaced(rest);
        if unspaced(rest).len() > 0 {
            lemma_items_finite(unspaced(rest).skip(1));
        }
    }
}

/// And for the members of an object.
proof fn lemma_members_finite(s: Text)
    ensures
        members(s) matches Some((of, _)) ==> forall|i: int|
            0 <= i < of.len() ==> is_finite((#[trigger] of[i]).1),
    decreases s.len(), 3nat,
{
    lemma_unspaced(s);
    let t = unspaced(s);
    if t.len() > 0 {
        if let Some((_, rest)) = string_rest(t.skip(1)) {
            let colon = unspaced(rest);
            if starts(colon, seq![':']) && colon.len() <= s.len() {
                let body = colon.skip(1);
                lemma_value_finite(body);
                lemma_value(body);
                if let Some((_, rest)) = value(body) {
                    lemma_unspaced(rest);
                    if unspaced(rest).len() > 0 {
                        lemma_members_finite(unspaced(rest).skip(1));
                    }
                }
            }
        }
    }
}

} // verus!
