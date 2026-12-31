//! What the decimal digits of a text are read as, which `subnet()` uses.
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::trimmed_start;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::is_finite;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    decimal, digit, digits_value, fits, is_exponent, is_number, leading, read_number, read_real,
    unsigned,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::written::lemma_decimal;
use vstd::prelude::*;

verus! {

pub(super) open spec fn is_digit(c: char) -> bool {
    '0' <= c && c <= '9'
}

/// Digits and nothing else, if anything.
pub(super) open spec fn of_digits(s: Text) -> bool {
    forall|i: int| 0 <= i < s.len() ==> is_digit(#[trigger] s[i])
}

/// The characters of a text, as those that are trimmed.
pub(super) open spec fn among(chars: Text) -> spec_fn(char) -> bool {
    |c: char| chars.contains(c)
}

/// A character more at the end is one more of what is left.
proof fn lemma_trim_push(p: Text, d: char, f: spec_fn(char) -> bool)
    ensures
        trimmed_start(p.push(d), f) == (if trimmed_start(p, f).len() == 0 {
            trimmed_start(seq![d], f)
        } else {
            trimmed_start(p, f).push(d)
        }),
    decreases p.len(),
{
    if p.len() == 0 {
        assert(p.push(d) =~= seq![d]);
    } else {
        assert(p.push(d)[0] == p[0]);
        assert(p.push(d).skip(1) =~= p.skip(1).push(d));
        if f(p[0]) {
            lemma_trim_push(p.skip(1), d, f);
        }
    }
}

/// What is left of digits without their first noughts writes their number.
pub(super) open spec fn shortest(n: nat) -> Text {
    if n == 0 {
        Seq::empty()
    } else {
        decimal(n)
    }
}

pub(super) proof fn lemma_without_noughts(s: Text)
    requires
        of_digits(s),
    ensures
        trimmed_start(s, among("0"@)) == shortest(digits_value(s)),
    decreases s.len(),
{
    reveal_strlit("0");
    let f = among("0"@);
    assert(forall|c: char| #[trigger] f(c) <==> c == '0') by {
        assert forall|c: char| #[trigger] f(c) <==> c == '0' by {
            assert("0"@ =~= seq!['0']);
            if c == '0' {
                assert("0"@[0] == c);
            }
        }
    }
    if s.len() > 0 {
        let (p, d) = (s.drop_last(), s.last());
        assert(s =~= p.push(d));
        assert(is_digit(d));
        assert forall|i: int| 0 <= i < p.len() implies is_digit(#[trigger] p[i]) by {
            assert(p[i] == s[i]);
        }
        lemma_without_noughts(p);
        lemma_trim_push(p, d, f);
        let (before, n) = (digits_value(p), digits_value(s));
        let k = (d as nat - 48) as nat;
        assert(n == 10 * before + k);
        assert(digit(k as int) == d);
        if before == 0 {
            assert(seq![d].skip(1) =~= Seq::<char>::empty());
            assert(trimmed_start(Seq::<char>::empty(), f) =~= Seq::<char>::empty());
            if k > 0 {
                assert(n == k);
                assert(decimal(n) =~= seq![d]);
            }
        } else {
            lemma_decimal(before);
            assert(n >= 10);
            assert(n / 10 == before && n % 10 == k);
            assert(decimal(n) == decimal(before).push(d));
        }
    }
}

proof fn lemma_leading_digits(s: Text)
    requires
        of_digits(s),
    ensures
        leading(s) == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        let later = s.skip(1);
        assert(is_digit(s[0]));
        assert forall|i: int| 0 <= i < later.len() implies is_digit(#[trigger] later[i]) by {
            assert(later[i] == s[i + 1]);
        }
        lemma_leading_digits(later);
    }
}

/// Digits are read as a whole number where it fits 64 bits, else as the double next to it.
pub(super) proof fn lemma_read_digits(s: Text)
    requires
        of_digits(s),
        s.len() > 0,
    ensures
        read_number(s) == (if fits(digits_value(s) as int) {
            Some(Value::Int(digits_value(s) as int))
        } else if is_finite(read_real(s)) {
            Some(Value::Real(read_real(s)))
        } else {
            None::<Value>
        }),
{
    assert(is_digit(s[0]));
    assert(unsigned(s) == s);
    lemma_leading_digits(s);
    let rest = s.skip(s.len() as int);
    assert(rest.len() == 0);
    assert(is_exponent(rest));
    assert(is_number(s));
}

} // verus!
