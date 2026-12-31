//! `parseInt()`: the number that the digits of a text write, the base 10 as any number is read
//! (`parsed`) and another base as the sum of each digit times its weight.
//!
//! What is proved: the term is worth what `meaning`'s `parse_int_of` says of the value, and
//! the call's box where that says nothing.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{all_texts, trimmed_start};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    between, call, function, group_text, length, list_sum, operands, present as there_are,
    some_list, some_missing,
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
use opentide_semantics::number::fraction;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{self, int_value, whole};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{ascii_lower, decimal, find, fits, joined, split, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Fraction;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::TextUnit as Unit;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Whole;
use vstd::prelude::*;
use vstd::string::StrSliceExecFns;

#[cfg(verus_keep_ghost)]
use crate::called::{
    bare, comes_out, in_case, lemma_call_worth, lemma_called, lemma_calls, lemma_mapped_worth,
    made_call, over_each, per_text,
};
use crate::called::{in_ascii_case, mapped, plain_call};
use crate::cast::as_a;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each, says_function, says_term, terms_say};
#[cfg(verus_keep_ghost)]
use crate::placed::each_when;
use crate::placed::{any, both, present, term};
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_any_value;
#[cfg(verus_keep_ghost)]
use crate::told::lemma_plain_gives;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_constant_worth, there, true_when, worth};
use crate::words::{Kind, TextUnit};

#[cfg(verus_keep_ghost)]
use super::super::compared::{meant, text_is};
#[cfg(verus_keep_ghost)]
use super::super::edits::characters::{
    cut, lemma_between, lemma_substring_node, lemma_substring_out,
};
#[cfg(verus_keep_ghost)]
use super::super::edits::made::lemma_length_worth;
#[cfg(verus_keep_ghost)]
use super::super::elements::lemma_list;
#[cfg(verus_keep_ghost)]
use super::super::given::lemma_argument;
use super::super::given::{Named, named};
#[cfg(verus_keep_ghost)]
use super::super::meaning::numbers::{
    all_digits, digit_in, horner, parse_int_of, swapped, unprefixed,
};
#[cfg(verus_keep_ghost)]
use super::super::meaning::numbers::{parse_int_given, written_or};
#[cfg(verus_keep_ghost)]
use super::super::meaning::values::{named_value, written_int};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, open_name, other};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{args_of, argument, field};
#[cfg(verus_keep_ghost)]
use super::super::seen::{lemma_field_seen, lemma_seen};
#[cfg(verus_keep_ghost)]
use super::super::seen::{one_string, vendors};
use super::super::steps::given;
use super::super::texts::chosen_if;
use super::super::values::leaves::{Written, place_of};
use super::super::{Columns, Lowerer};
#[cfg(verus_keep_ghost)]
use super::digit_texts::among;
#[cfg(verus_keep_ghost)]
use super::digit_texts::lemma_read_digits;
#[cfg(verus_keep_ghost)]
use super::parsed::stripped;
#[cfg(verus_keep_ghost)]
use super::parsed::{lemma_of_ten, of_ten};
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Arg;
use opentide_cql::reading::Call;

/// The names of keys and functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// The digits of the greatest base, in lower case, from nought up.
pub const DIGITS: &str = "0123456789abcdefghijklmnopqrstuvwxyz";

// ---- Digits and their weights
/// The digits of a base.
spec fn alphabet(radix: int) -> Text {
    DIGITS@.take(radix)
}

/// The digit of this value, in lower case.
spec fn letter(k: int) -> char {
    if k < 10 {
        (48 + k) as u8 as char
    } else {
        (87 + k) as u8 as char
    }
}

/// The alphabet is the digits in their order.
proof fn lemma_alphabet()
    ensures
        DIGITS@.len() == 36,
        forall|k: int| 0 <= k < 36 ==> #[trigger] DIGITS@[k] == letter(k),
{
    reveal_strlit("0123456789abcdefghijklmnopqrstuvwxyz");
    let all = seq![
        '0',
        '1',
        '2',
        '3',
        '4',
        '5',
        '6',
        '7',
        '8',
        '9',
        'a',
        'b',
        'c',
        'd',
        'e',
        'f',
        'g',
        'h',
        'i',
        'j',
        'k',
        'l',
        'm',
        'n',
        'o',
        'p',
        'q',
        'r',
        's',
        't',
        'u',
        'v',
        'w',
        'x',
        'y',
        'z',
    ];
    assert(DIGITS@ =~= all);
    assert forall|k: int| 0 <= k < 36 implies #[trigger] DIGITS@[k] == letter(k) by {
        assert(DIGITS@[k] == all[k]);
    }
}

/// A character in lower case is the digit of its value, and of a base only where the
/// value is below it.
proof fn lemma_digit(c: char, radix: int)
    requires
        2 <= radix <= 36,
    ensures
        digit_in(ascii_lower(c), radix) == digit_in(c, radix),
        digit_in(c, radix) matches Some(d) ==> 0 <= d < radix && ascii_lower(c) == letter(d),
        digit_in(ascii_lower(c), radix) is Some <==> alphabet(radix).contains(ascii_lower(c)),
{
    lemma_alphabet();
    let low = ascii_lower(c);
    let of = alphabet(radix);
    assert forall|k: int| 0 <= k < radix implies #[trigger] of[k] == letter(k) && digit_in(
        of[k],
        radix,
    ) == Some(k) by {
        assert(of[k] == DIGITS@[k]);
    }
    if let Some(d) = digit_in(c, radix) {
        assert(low == letter(d));
        assert(of[d] == low);
    }
    if of.contains(low) {
        let k = choose|k: int| 0 <= k < of.len() && of[k] == low;
        assert(digit_in(of[k], radix) == Some(k));
    }
}

/// Where a character stands in a text whose characters differ before it.
proof fn lemma_find_one(of: Text, c: char, at: nat, from: nat)
    requires
        from <= at < of.len(),
        of[at as int] == c,
        forall|k: int| from <= k < at ==> #[trigger] of[k] != c,
    ensures
        find(of, seq![c], from) == Some(at),
    decreases at - from,
{
    let rest = of.skip(from as int);
    assert(rest.take(1) =~= seq![of[from as int]]);
    assert(seq![of[from as int]][0] == of[from as int]);
    if from < at {
        assert(!starts(rest, seq![c])) by {
            if rest.take(1) == seq![c] {
                assert(seq![c][0] == c);
            }
        }
        lemma_find_one(of, c, at, from + 1);
    }
}

/// The value of the digit at a place of a text; nought past its end.
spec fn value_at(t: Text, at: int, radix: int) -> int {
    if 0 <= at < t.len() {
        match digit_in(t[at], radix) {
            Some(d) => d,
            None => 0,
        }
    } else {
        0
    }
}

/// Each character is a digit of the base, in lower case.
spec fn lowered_digits(t: Text, radix: int) -> bool {
    forall|i: int| 0 <= i < t.len() ==> alphabet(radix).contains(#[trigger] t[i])
}

/// Where the alphabet has a character of such a text; the start of it past the end.
proof fn lemma_found(t: Text, at: int, radix: int)
    requires
        2 <= radix <= 36,
        0 <= at,
        lowered_digits(t, radix),
    ensures
        find(alphabet(radix), between(t, Unit::Char, at, at + 1), 0) == Some(
            value_at(t, at, radix) as nat,
        ),
        0 <= value_at(t, at, radix) < radix,
{
    lemma_alphabet();
    lemma_between(t, at, at + 1);
    let of = alphabet(radix);
    let part = between(t, Unit::Char, at, at + 1);
    if at < t.len() {
        let c = t[at];
        assert(part =~= seq![c]);
        assert(of.contains(c));
        let k = choose|k: int| 0 <= k < of.len() && of[k] == c;
        assert(of[k] == DIGITS@[k]);
        assert(digit_in(c, radix) == Some(k));
        assert forall|j: int| 0 <= j < k implies #[trigger] of[j] != c by {
            assert(of[j] == DIGITS@[j]);
        }
        lemma_find_one(of, c, k as nat, 0);
    } else {
        assert(part.len() == 0);
        assert(of.skip(0).take(0) =~= part);
        assert(starts(of.skip(0), part));
    }
}

/// `radix` to the power `k`.
spec fn power(radix: int, k: nat) -> int
    decreases k,
{
    if k == 0 {
        1
    } else {
        power(radix, (k - 1) as nat) * radix
    }
}

proof fn lemma_power_grows(radix: int, a: nat, b: nat)
    requires
        radix >= 1,
        a <= b,
    ensures
        0 < power(radix, a) <= power(radix, b),
    decreases b,
{
    if b > 0 {
        let below = (b - 1) as nat;
        if a < b {
            lemma_power_grows(radix, a, below);
        } else {
            lemma_power_grows(radix, below, below);
        }
        let p = power(radix, below);
        assert(p * radix >= p) by (nonlinear_arith)
            requires
                p > 0,
                radix >= 1,
        ;
        if a == b {
            assert(power(radix, a) == p * radix);
        }
    }
}

// ---- The digits of a text, summed
/// The value of each place, each `(at, weight)`: the digit there times the weight.
spec fn products(t: Text, radix: int, places: Seq<(i64, i64)>) -> Seq<int> {
    Seq::new(places.len(), |k: int| value_at(t, places[k].0 as int, radix) * places[k].1)
}

spec fn summed(values: Seq<int>) -> int
    decreases values.len(),
{
    if values.len() == 0 {
        0
    } else {
        summed(values.drop_last()) + values.last()
    }
}

/// Every product fits 64 bits.
spec fn all_fit(t: Text, radix: int, places: Seq<(i64, i64)>) -> bool {
    forall|k: int| 0 <= k < places.len() ==> fits(#[trigger] products(t, radix, places)[k])
}

/// Each place stands in no text before its start, and weighs no less than nothing.
spec fn placed_well(places: Seq<(i64, i64)>) -> bool {
    forall|k: int|
        0 <= k < places.len() ==> 0 <= (#[trigger] places[k]).0 < 0x7fff_ffff && places[k].1 >= 0
}

/// The values of those products.
spec fn numbers(t: Text, radix: int, places: Seq<(i64, i64)>) -> Seq<Value> {
    products(t, radix, places).map_values(|n: int| Value::Int(n))
}

/// The whole numbers of a list sum to their sum.
proof fn lemma_ints(of: Seq<int>)
    requires
        forall|k: int| 0 <= k < of.len() ==> fits(#[trigger] of[k]),
    ensures
        ({
            let values = of.map_values(|n: int| Value::Int(n));
            &&& operands(values) == Some(values)
            &&& opentide_semantics::aggregate::sum(values) == (summed(of), 1int)
        }),
    decreases of.len(),
{
    let values = of.map_values(|n: int| Value::Int(n));
    if of.len() > 0 {
        let before = of.drop_last();
        assert forall|k: int| 0 <= k < before.len() implies fits(#[trigger] before[k]) by {
            assert(before[k] == of[k]);
        }
        lemma_ints(before);
        assert(values.drop_last() =~= before.map_values(|n: int| Value::Int(n)));
        assert(values.last() == Value::Int(of.last()));
        assert(number::operand(Value::Int(of.last())) == Some(Value::Int(of.last())));
        assert(values.drop_last().push(values.last()) =~= values);
    } else {
        assert(values =~= Seq::<Value>::empty());
    }
}

/// `list_sum` of whole numbers is their sum where 64 bits hold it.
proof fn lemma_list_sum(of: Seq<int>)
    requires
        of.len() > 0,
        forall|k: int| 0 <= k < of.len() ==> fits(#[trigger] of[k]),
    ensures
        list_sum(of.map_values(|n: int| Value::Int(n))) == int_value(summed(of)),
{
    let values = of.map_values(|n: int| Value::Int(n));
    lemma_ints(of);
    assert forall|k: int| 0 <= k < values.len() implies (#[trigger] values[k]) is Int by {}
}

// ---- What the meaning says
/// The number that digits write, as far as 64 bits hold it.
pub(in crate::cql) open spec fn counted(e: Env, n: int) -> Value {
    if n < 0x8000_0000_0000_0000 {
        Value::Int(n)
    } else {
        (e.opened)(open_name("parse_int_range"@)).value
    }
}

/// What `parseInt()` of another base gives for a value: `other` where it is the vendor's.
pub(in crate::cql) open spec fn of_base(
    e: Env,
    v: Value,
    radix: int,
    little: bool,
    other: Value,
) -> Value {
    match as_text(v) {
        None => Value::Missing,
        Some(t) => if starts(t, "-"@) {
            (e.opened)(open_name("parse_int_range"@)).value
        } else if (radix == 16 && starts(t, "0X"@)) || (radix != 16 && (starts(t, "0x"@) || starts(
            t,
            "0X"@,
        ) || starts(t, "16#"@))) {
            other
        } else {
            of_bare(e, unprefixed(t), radix, little)
        },
    }
}

/// The same of the digits without a prefix.
pub(in crate::cql) open spec fn of_bare(e: Env, d: Text, radix: int, little: bool) -> Value {
    if !all_digits(d, radix) {
        Value::Missing
    } else if !little {
        counted(e, horner(d, radix))
    } else if d.len() % 2 == 1 {
        (e.opened)(open_name("parse_int_range"@)).value
    } else {
        counted(e, horner(swapped(d), radix))
    }
}

/// That is what `meaning` says.
pub(in crate::cql) proof fn lemma_of_base(
    q: Asked,
    v: Value,
    radix: int,
    little: bool,
    other: Value,
)
    requires
        radix != 10,
    ensures
        of_base(q.env, v, radix, little, other) == (match parse_int_of(q, v, radix, little) {
            Some(x) => x,
            None => other,
        }),
{
    if let Some(t) = as_text(v) {
        lemma_prefixes(t);
    }
}

/// How a text begins.
proof fn lemma_prefixes(t: Text)
    ensures
        starts(t, "-"@) <==> (t.len() > 0 && t[0] == '-'),
        starts(t, "0x"@) <==> (t.len() >= 2 && t[0] == '0' && t[1] == 'x'),
        starts(t, "0X"@) <==> (t.len() >= 2 && t[0] == '0' && t[1] == 'X'),
        starts(t, "16#"@) <==> (t.len() >= 3 && t[0] == '1' && t[1] == '6' && t[2] == '#'),
        !(starts(t, "0x"@) || starts(t, "0X"@) || starts(t, "16#"@)) ==> unprefixed(t) == t,
        starts(t, "0x"@) || starts(t, "0X"@) ==> unprefixed(t) == t.skip(2),
        starts(t, "16#"@) ==> unprefixed(t) == t.skip(3),
        starts(t, "0x"@) || starts(t, "0X"@) || starts(t, "16#"@) ==> unprefixed(t) != t,
{
    letters!["-" "0x" "0X" "16#"];
    assert(starts(t, "-"@) <==> (t.len() > 0 && t[0] == '-')) by {
        assert("-"@ =~= seq!['-']);
        if t.len() > 0 {
            assert(t.take(1) =~= seq![t[0]]);
            assert(seq![t[0]][0] == t[0]);
        }
    }
    assert(starts(t, "0x"@) <==> (t.len() >= 2 && t[0] == '0' && t[1] == 'x')) by {
        assert("0x"@ =~= seq!['0', 'x']);
        if t.len() >= 2 {
            assert(t.take(2) =~= seq![t[0], t[1]]);
            assert(seq![t[0], t[1]][0] == t[0] && seq![t[0], t[1]][1] == t[1]);
        }
    }
    assert(starts(t, "0X"@) <==> (t.len() >= 2 && t[0] == '0' && t[1] == 'X')) by {
        assert("0X"@ =~= seq!['0', 'X']);
        if t.len() >= 2 {
            assert(t.take(2) =~= seq![t[0], t[1]]);
            assert(seq![t[0], t[1]][0] == t[0] && seq![t[0], t[1]][1] == t[1]);
        }
    }
    assert(starts(t, "16#"@) <==> (t.len() >= 3 && t[0] == '1' && t[1] == '6' && t[2] == '#')) by {
        assert("16#"@ =~= seq!['1', '6', '#']);
        if t.len() >= 3 {
            assert(t.take(3) =~= seq![t[0], t[1], t[2]]);
            let of = seq![t[0], t[1], t[2]];
            assert(of[0] == t[0] && of[1] == t[1] && of[2] == t[2]);
        }
    }
    if starts(t, "0x"@) || starts(t, "0X"@) || starts(t, "16#"@) {
        assert(unprefixed(t).len() < t.len());
    }
}

// ---- Horner's sum as a sum of places
/// The same sum from the last digit on: `weighted(t, radix, n)` is the value of the last
/// `n` places of the text turned round.
spec fn weighted(t: Text, radix: int, n: nat) -> int
    decreases n,
{
    if n == 0 {
        0
    } else {
        weighted(t, radix, (n - 1) as nat) + value_at(t, n - 1, radix) * power(
            radix,
            (n - 1) as nat,
        )
    }
}

/// The first place apart from the others.
proof fn lemma_weighted_front(t: Text, radix: int, n: nat)
    requires
        t.len() > 0,
    ensures
        weighted(t, radix, n + 1) == value_at(t, 0, radix) + radix * weighted(t.skip(1), radix, n),
    decreases n,
{
    reveal_with_fuel(weighted, 2);
    reveal_with_fuel(power, 2);
    if n > 0 {
        let less = (n - 1) as nat;
        lemma_weighted_front(t, radix, less);
        let later = t.skip(1);
        assert(value_at(t, n as int, radix) == value_at(later, n - 1, radix));
        let (a, b, p) = (
            weighted(later, radix, less),
            value_at(later, n - 1, radix),
            power(radix, less),
        );
        assert(power(radix, n) == p * radix);
        assert(radix * a + b * (p * radix) == radix * (a + b * p)) by (nonlinear_arith);
    } else {
        assert(weighted(t, radix, 1) == value_at(t, 0, radix));
    }
}

/// Past the end there is nothing more.
proof fn lemma_weighted_past(t: Text, radix: int, n: nat, m: nat)
    requires
        t.len() <= n <= m,
    ensures
        weighted(t, radix, m) == weighted(t, radix, n),
    decreases m,
{
    if m > n {
        lemma_weighted_past(t, radix, n, (m - 1) as nat);
        assert(value_at(t, m - 1, radix) == 0);
    }
}

/// The sum that `parseInt()` is of digits, by the digits turned round.
proof fn lemma_horner(t: Text, radix: int)
    ensures
        horner(t, radix) == weighted(t.reverse(), radix, t.len()),
    decreases t.len(),
{
    if t.len() > 0 {
        let before = t.drop_last();
        lemma_horner(before, radix);
        let turned = t.reverse();
        assert(turned.skip(1) =~= before.reverse());
        lemma_weighted_front(turned, radix, before.len());
        assert(turned[0] == t.last());
        let n = before.len() as nat;
        assert(n + 1 == t.len());
        assert(horner(before, radix) * radix == radix * horner(before, radix)) by (nonlinear_arith);
    }
}

/// A sum of places with digits of a base is below the power of the next.
proof fn lemma_weighted_below(t: Text, radix: int, n: nat)
    requires
        2 <= radix <= 36,
        lowered_digits(t, radix),
    ensures
        0 <= weighted(t, radix, n) < power(radix, n),
    decreases n,
{
    if n > 0 {
        let less = (n - 1) as nat;
        lemma_weighted_below(t, radix, less);
        lemma_found(t, n - 1, radix);
        lemma_power_grows(radix, less, less);
        let (w, v, p) = (weighted(t, radix, less), value_at(t, n - 1, radix), power(radix, less));
        assert(w + v * p < p * radix && 0 <= w + v * p) by (nonlinear_arith)
            requires
                0 <= w < p,
                0 <= v < radix,
                p > 0,
        ;
    }
}

/// And it is at least the weight of a place that has no nought.
proof fn lemma_weighted_least(t: Text, radix: int, n: nat, at: nat)
    requires
        2 <= radix <= 36,
        at < n,
        value_at(t, at as int, radix) >= 0,
        forall|i: int| #[trigger] value_at(t, i, radix) >= 0,
    ensures
        weighted(t, radix, n) >= value_at(t, at as int, radix) * power(radix, at),
    decreases n,
{
    let less = (n - 1) as nat;
    lemma_power_grows(radix, less, less);
    let (v, p) = (value_at(t, n - 1, radix), power(radix, less));
    assert(v * p >= 0) by (nonlinear_arith)
        requires
            v >= 0,
            p > 0,
    ;
    if at < less {
        lemma_weighted_least(t, radix, less, at);
    } else {
        lemma_weighted_none(t, radix, less);
    }
}

/// A sum of places that hold no less than nothing is no less than nothing.
proof fn lemma_weighted_none(t: Text, radix: int, n: nat)
    requires
        radix >= 1,
        forall|i: int| #[trigger] value_at(t, i, radix) >= 0,
    ensures
        weighted(t, radix, n) >= 0,
    decreases n,
{
    if n > 0 {
        let less = (n - 1) as nat;
        lemma_weighted_none(t, radix, less);
        lemma_power_grows(radix, less, less);
        let (v, p) = (value_at(t, n - 1, radix), power(radix, less));
        assert(v * p >= 0) by (nonlinear_arith)
            requires
                v >= 0,
                p > 0,
        ;
    }
}

/// The noughts in front add nothing.
proof fn lemma_horner_zeros(t: Text, radix: int, zeros: spec_fn(char) -> bool)
    requires
        forall|c: char| #[trigger] zeros(c) <==> c == '0',
    ensures
        horner(opentide_semantics::function::trimmed_start(t, zeros), radix) == horner(t, radix),
    decreases t.len(),
{
    if t.len() > 0 && zeros(t[0]) {
        lemma_horner_zeros(t.skip(1), radix, zeros);
        lemma_horner_nought(t.skip(1), radix);
        assert(seq!['0'] + t.skip(1) =~= t);
    }
}

proof fn lemma_horner_nought(t: Text, radix: int)
    ensures
        horner(seq!['0'] + t, radix) == horner(t, radix),
    decreases t.len(),
{
    let all = seq!['0'] + t;
    if t.len() == 0 {
        assert(all.drop_last() =~= Seq::<char>::empty());
        assert(horner(Seq::<char>::empty(), radix) == 0);
        assert(all.last() == '0');
        assert(digit_in('0', radix) matches Some(d) ==> d == 0);
        assert(0 * radix == 0);
    } else {
        lemma_horner_nought(t.drop_last(), radix);
        assert(all.drop_last() =~= seq!['0'] + t.drop_last());
        assert(all.last() == t.last());
    }
}

} // verus!

verus! {

// ---- Lower case
/// A text with `A` to `Z` in lower case writes the same digits.
proof fn lemma_lowered(s: Text, radix: int)
    requires
        2 <= radix <= 36,
    ensures
        all_digits(s, radix) <==> s.len() > 0 && lowered_digits(in_case(s, false), radix),
        horner(in_case(s, false), radix) == horner(s, radix),
        horner(swapped(in_case(s, false)), radix) == horner(swapped(s), radix),
{
    let low = in_case(s, false);
    assert forall|i: int| 0 <= i < s.len() implies digit_in(#[trigger] low[i], radix) == digit_in(
        s[i],
        radix,
    ) && (digit_in(s[i], radix) is Some <==> alphabet(radix).contains(low[i])) by {
        lemma_digit(s[i], radix);
    }
    if all_digits(s, radix) {
        assert forall|i: int| 0 <= i < low.len() implies alphabet(radix).contains(
            #[trigger] low[i],
        ) by {
            assert(digit_in(s[i], radix) is Some);
        }
    }
    if s.len() > 0 && lowered_digits(low, radix) {
        assert forall|i: int| 0 <= i < s.len() implies digit_in(#[trigger] s[i], radix) is Some by {
            assert(alphabet(radix).contains(low[i]));
        }
    }
    lemma_horner_alike(low, s, radix);
    lemma_swapped_lowered(s);
    lemma_swapped_len(s);
    let turned = swapped(s);
    assert forall|i: int| 0 <= i < turned.len() implies digit_in(
        #[trigger] in_case(turned, false)[i],
        radix,
    ) == digit_in(turned[i], radix) by {
        lemma_digit(turned[i], radix);
    }
    lemma_horner_alike(in_case(turned, false), turned, radix);
}

proof fn lemma_horner_alike(a: Text, b: Text, radix: int)
    requires
        a.len() == b.len(),
        forall|i: int|
            0 <= i < a.len() ==> digit_in(#[trigger] a[i], radix) == digit_in(b[i], radix),
    ensures
        horner(a, radix) == horner(b, radix),
    decreases a.len(),
{
    if a.len() > 0 {
        let (x, y) = (a.drop_last(), b.drop_last());
        assert forall|i: int| 0 <= i < x.len() implies digit_in(#[trigger] x[i], radix) == digit_in(
            y[i],
            radix,
        ) by {
            assert(x[i] == a[i] && y[i] == b[i]);
        }
        lemma_horner_alike(x, y, radix);
        assert(digit_in(a[a.len() - 1], radix) == digit_in(b[a.len() - 1], radix));
    }
}

proof fn lemma_swapped_len(s: Text)
    ensures
        swapped(s).len() == s.len(),
    decreases s.len(),
{
    if s.len() >= 2 {
        lemma_swapped_len(s.take(s.len() - 2));
    }
}

proof fn lemma_swapped_lowered(s: Text)
    ensures
        swapped(in_case(s, false)) == in_case(swapped(s), false),
    decreases s.len(),
{
    let low = in_case(s, false);
    if s.len() >= 2 {
        let rest = s.take(s.len() - 2);
        lemma_swapped_lowered(rest);
        lemma_swapped_len(rest);
        assert(low.take(low.len() - 2) =~= in_case(rest, false));
        assert(swapped(low) =~= in_case(swapped(s), false));
    } else {
        assert(swapped(low) =~= in_case(swapped(s), false));
    }
}

// ---- Pairs, the last first
/// The sum over the first `m` pairs of digits, each pair weighing more than the one before.
spec fn pairs(t: Text, radix: int, m: nat) -> int
    decreases m,
{
    if m == 0 {
        0
    } else {
        let p = (m - 1) as nat;
        pairs(t, radix, p) + (value_at(t, (2 * p) as int, radix) * radix + value_at(
            t,
            (2 * p + 1) as int,
            radix,
        )) * power(radix, 2 * p)
    }
}

proof fn lemma_horner_append(a: Text, b: Text, radix: int)
    ensures
        horner(a + b, radix) == horner(a, radix) * power(radix, b.len()) + horner(b, radix),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        let less = b.drop_last();
        lemma_horner_append(a, less, radix);
        assert((a + b).drop_last() =~= a + less);
        assert((a + b).last() == b.last());
        let (x, p, y) = (horner(a, radix), power(radix, less.len()), horner(less, radix));
        assert(power(radix, b.len()) == p * radix);
        assert((x * p + y) * radix == x * (p * radix) + y * radix) by (nonlinear_arith);
    }
}

/// Digits of the same places give the same pairs.
proof fn lemma_pairs_of_front(a: Text, b: Text, radix: int, m: nat)
    requires
        2 * m <= a.len() <= b.len(),
        a == b.take(a.len() as int),
    ensures
        pairs(a, radix, m) == pairs(b, radix, m),
    decreases m,
{
    if m > 0 {
        lemma_pairs_of_front(a, b, radix, (m - 1) as nat);
        assert(a[2 * m - 2] == b[2 * m - 2] && a[2 * m - 1] == b[2 * m - 1]);
    }
}

/// The number of the pairs turned round is the sum over them.
proof fn lemma_swapped_pairs(t: Text, radix: int, m: nat)
    requires
        t.len() == 2 * m,
    ensures
        horner(swapped(t), radix) == pairs(t, radix, m),
    decreases m,
{
    if m == 0 {
        assert(swapped(t) =~= Seq::<char>::empty());
    } else {
        let p = (m - 1) as nat;
        let front = t.take(t.len() - 2);
        let last = t.subrange(t.len() - 2, t.len() as int);
        lemma_swapped_pairs(front, radix, p);
        lemma_swapped_len(front);
        lemma_horner_append(last, swapped(front), radix);
        lemma_pairs_of_front(front, t, radix, p);
        assert(last.drop_last() =~= seq![t[(2 * p) as int]]);
        assert(seq![t[(2 * p) as int]].drop_last() =~= Seq::<char>::empty());
        assert(horner(Seq::<char>::empty(), radix) == 0);
        reveal_with_fuel(horner, 3);
        assert(horner(last, radix) == value_at(t, (2 * p) as int, radix) * radix + value_at(
            t,
            (2 * p + 1) as int,
            radix,
        ));
    }
}

/// Past the digits, and where they are noughts, a pair adds nothing.
proof fn lemma_pairs_past(t: Text, radix: int, n: nat, m: nat)
    requires
        n <= m,
        forall|i: int| 2 * n <= i ==> #[trigger] value_at(t, i, radix) == 0,
    ensures
        pairs(t, radix, m) == pairs(t, radix, n),
    decreases m,
{
    if m > n {
        let p = (m - 1) as nat;
        lemma_pairs_past(t, radix, n, p);
        assert(value_at(t, (2 * p) as int, radix) == 0 && value_at(t, (2 * p + 1) as int, radix)
            == 0);
        let w = power(radix, 2 * p);
        assert((0 * radix + 0) * w == 0) by (nonlinear_arith);
    }
}

/// A digit that is no nought makes the sum at least the weight of its pair.
proof fn lemma_pairs_least(t: Text, radix: int, m: nat, at: nat)
    requires
        2 <= radix,
        at < 2 * m,
        value_at(t, at as int, radix) > 0,
        forall|i: int| #[trigger] value_at(t, i, radix) >= 0,
    ensures
        pairs(t, radix, m) >= power(radix, (2 * (at / 2)) as nat),
    decreases m,
{
    let p = (m - 1) as nat;
    lemma_power_grows(radix, 2 * p, 2 * p);
    let (a, b, w) = (
        value_at(t, (2 * p) as int, radix),
        value_at(t, (2 * p + 1) as int, radix),
        power(radix, 2 * p),
    );
    assert((a * radix + b) * w >= 0) by (nonlinear_arith)
        requires
            a >= 0,
            b >= 0,
            radix >= 2,
            w > 0,
    ;
    if at < 2 * p {
        lemma_pairs_least(t, radix, p, at);
    } else {
        lemma_pairs_none(t, radix, p);
        assert(at / 2 == p);
        assert((a * radix + b) * w >= w) by (nonlinear_arith)
            requires
                a >= 0,
                b >= 0,
                a > 0 || b > 0,
                radix >= 2,
                w > 0,
        ;
    }
}

proof fn lemma_pairs_none(t: Text, radix: int, m: nat)
    requires
        1 <= radix,
        forall|i: int| #[trigger] value_at(t, i, radix) >= 0,
    ensures
        pairs(t, radix, m) >= 0,
    decreases m,
{
    if m > 0 {
        let p = (m - 1) as nat;
        lemma_pairs_none(t, radix, p);
        lemma_power_grows(radix, 2 * p, 2 * p);
        let (a, b, w) = (
            value_at(t, (2 * p) as int, radix),
            value_at(t, (2 * p + 1) as int, radix),
            power(radix, 2 * p),
        );
        assert((a * radix + b) * w >= 0) by (nonlinear_arith)
            requires
                a >= 0,
                b >= 0,
                radix >= 1,
                w > 0,
        ;
    }
}

/// No digit weighs less than nothing.
proof fn lemma_values(t: Text, radix: int)
    requires
        2 <= radix <= 36,
    ensures
        forall|i: int| 0 <= #[trigger] value_at(t, i, radix) < radix,
{
    assert forall|i: int| 0 <= #[trigger] value_at(t, i, radix) < radix by {
        if 0 <= i < t.len() {
            lemma_digit(t[i], radix);
        }
    }
}

// ---- How many there are
/// Whether `parseInt()` takes a number of digits for odd: by their count up to sixteen, and
/// past it, where they are noughts, by what is left of them when the pairs are taken out.
spec fn odd_of(t: Text) -> bool {
    let tail = if 16 <= t.len() {
        t.skip(16)
    } else {
        Seq::empty()
    };
    (tail.len() == 0 && t.len() % 2 == 1) || joined(split(tail, "00"@), ""@).len() != 0
}

/// Noughts with the pairs of them taken out: one is left of an odd number.
proof fn lemma_pairs_out(t: Text)
    requires
        forall|i: int| 0 <= i < t.len() ==> #[trigger] t[i] == '0',
    ensures
        joined(split(t, "00"@), ""@) == (if t.len() % 2 == 0 {
            Seq::<char>::empty()
        } else {
            seq!['0']
        }),
    decreases t.len(),
{
    reveal_strlit("00");
    reveal_strlit("");
    assert(""@ =~= Seq::<char>::empty());
    assert("00"@ =~= seq!['0', '0']);
    if t.len() >= 2 {
        let rest = t.skip(2);
        assert(t.skip(0) =~= t);
        assert(t.take(2) =~= "00"@) by {
            assert(t[0] == '0' && t[1] == '0');
        }
        assert(starts(t, "00"@));
        assert(find(t, "00"@, 0) == Some(0nat));
        assert forall|i: int| 0 <= i < rest.len() implies #[trigger] rest[i] == '0' by {
            assert(rest[i] == t[i + 2]);
        }
        lemma_pairs_out(rest);
        assert(t.take(0) =~= Seq::<char>::empty());
        assert(split(t, "00"@) =~= seq![Seq::<char>::empty()] + split(rest, "00"@));
        lemma_joined_front(split(rest, "00"@));
    } else {
        assert(split(t, "00"@) =~= seq![t]);
        if t.len() == 1 {
            assert(t =~= seq!['0']) by {
                assert(t[0] == '0');
            }
        } else {
            assert(t =~= Seq::<char>::empty());
        }
    }
}

/// An empty part in front adds nothing where nothing stands between the parts.
proof fn lemma_joined_front(parts: Seq<Text>)
    ensures
        joined(seq![Seq::<char>::empty()] + parts, Seq::empty()) == joined(parts, Seq::empty()),
    decreases parts.len(),
{
    let none = Seq::<char>::empty();
    let all = seq![none] + parts;
    if parts.len() == 0 {
        assert(all =~= seq![none]);
    } else {
        let less = parts.drop_last();
        lemma_joined_front(less);
        assert(all.drop_last() =~= seq![none] + less);
        assert(all.last() == parts.last());
        assert(joined(all, none) =~= joined(seq![none] + less, none) + parts.last());
        if parts.len() == 1 {
            assert(seq![none] + less =~= seq![none]);
            assert(joined(all, none) =~= parts[0]);
        } else {
            assert(joined(parts, none) =~= joined(less, none) + parts.last());
        }
    }
}

proof fn lemma_odd(t: Text)
    requires
        forall|i: int| 16 <= i < t.len() ==> #[trigger] t[i] == '0',
    ensures
        odd_of(t) <==> t.len() % 2 == 1,
{
    let tail = if 16 <= t.len() {
        t.skip(16)
    } else {
        Seq::empty()
    };
    assert forall|i: int| 0 <= i < tail.len() implies #[trigger] tail[i] == '0' by {
        assert(tail[i] == t[i + 16]);
    }
    lemma_pairs_out(tail);
}

/// A digit of a base that is no nought is worth more than nothing.
proof fn lemma_positive(t: Text, at: int, radix: int)
    requires
        2 <= radix <= 36,
        0 <= at < t.len(),
        t[at] != '0',
        alphabet(radix).contains(t[at]),
    ensures
        value_at(t, at, radix) > 0,
{
    lemma_digit(t[at], radix);
    lemma_alphabet();
    let of = alphabet(radix);
    let k = choose|k: int| 0 <= k < of.len() && of[k] == t[at];
    assert(of[k] == DIGITS@[k]);
    assert(digit_in(t[at], radix) == Some(k));
    assert(k != 0);
}

proof fn lemma_texts_of(parts: Seq<Text>)
    ensures
        all_texts(parts.map_values(|s: Text| Value::Str(s))) == Some(parts),
    decreases parts.len(),
{
    let values = parts.map_values(|s: Text| Value::Str(s));
    if parts.len() > 0 {
        let less = parts.drop_last();
        lemma_texts_of(less);
        assert(values.drop_last() =~= less.map_values(|s: Text| Value::Str(s)));
        assert(values.last() == Value::Str(parts.last()));
        assert(as_text(values.last()) == Some(parts.last()));
        assert(less.push(parts.last()) =~= parts);
    } else {
        assert(values.len() == 0);
        assert(parts =~= Seq::<Text>::empty());
    }
}

/// What `split` gives of two texts.
proof fn lemma_split_function(e: Env, s: Text, by: Text, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        function(e, means::Function::Split, seq![Value::Str(s), Value::Str(by)], inner) == Ok::<
            Value,
            Stop,
        >(Value::List(split(s, by).map_values(|s: Text| Value::Str(s)))),
{
    hide(split);
    assert(group_text(as_text(seq![Value::Str(s), Value::Str(by)][1])) == by);
    reveal(function);
}

#[verifier::spinoff_prover]
proof fn lemma_split_out(e: Env, s: Text, by: Text)
    ensures
        comes_out(
            e,
            means::Function::Split,
            seq![Value::Str(s), Value::Str(by)],
            Value::List(split(s, by).map_values(|s: Text| Value::Str(s))),
        ),
{
    hide(split);
    let args = seq![Value::Str(s), Value::Str(by)];
    let out = Value::List(split(s, by).map_values(|s: Text| Value::Str(s)));
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::Split, args, false, inner) == Ok::<Value, Stop>(out) by {
        reveal(call);
        let own = args.map_values(|v: Value| one(v));
        assert(own =~= args);
        assert(!some_missing(args));
        assert(!some_list(args, 0));
        lemma_split_function(e, s, by, inner);
    }
}

proof fn lemma_join_out(e: Env, parts: Seq<Text>, by: Text)
    ensures
        comes_out(
            e,
            means::Function::Join,
            seq![Value::List(parts.map_values(|s: Text| Value::Str(s))), Value::Str(by)],
            Value::Str(joined(parts, by)),
        ),
{
    let list = Value::List(parts.map_values(|s: Text| Value::Str(s)));
    let args = seq![list, Value::Str(by)];
    lemma_texts_of(parts);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::Join, args, false, inner) == Ok::<Value, Stop>(
            Value::Str(joined(parts, by)),
        ) by {
        reveal(call);
        reveal(function);
        assert(!some_missing(args));
        assert(listed(list) == list->List_0);
        assert(as_text(args[1]) == Some(by));
    }
}

/// Two whole numbers leave this of each other.
proof fn lemma_halves(n: int)
    requires
        0 <= n,
        fits(n),
    ensures
        number::modulo(Value::Int(n), Value::Int(2), Whole::Floor) == Value::Int(n % 2),
{
    assert(number::operand(Value::Int(n)) == Some(Value::Int(n)));
    assert(fraction(Value::Int(n)) == (n, 1int));
    assert(fraction(Value::Int(2)) == (2int, 1int));
}

// ---- Places
/// The places of the digits of a text turned round: each digit and its weight.
spec fn straight(places: Seq<(i64, i64)>, radix: int) -> bool {
    forall|k: int|
        0 <= k < places.len() ==> (#[trigger] places[k]).0 == k && places[k].1 == power(
            radix,
            k as nat,
        )
}

proof fn lemma_straight(t: Text, radix: int, places: Seq<(i64, i64)>)
    requires
        straight(places, radix),
    ensures
        summed(products(t, radix, places)) == weighted(t, radix, places.len()),
    decreases places.len(),
{
    if places.len() > 0 {
        let less = places.drop_last();
        assert forall|k: int| 0 <= k < less.len() implies (#[trigger] less[k]).0 == k && less[k].1
            == power(radix, k as nat) by {
            assert(less[k] == places[k]);
        }
        lemma_straight(t, radix, less);
        assert(products(t, radix, places).drop_last() =~= products(t, radix, less));
        assert(places[less.len() as int].0 == less.len());
    }
}

/// The places of the pairs, the last first.
spec fn paired(places: Seq<(i64, i64)>, radix: int) -> bool {
    &&& places.len() % 2 == 0
    &&& forall|k: int|
        0 <= k < places.len() ==> (#[trigger] places[k]).0 == k && places[k].1 == power(
            radix,
            (if k % 2 == 0 {
                k + 1
            } else {
                k - 1
            }) as nat,
        )
}

proof fn lemma_paired(t: Text, radix: int, places: Seq<(i64, i64)>)
    requires
        paired(places, radix),
    ensures
        summed(products(t, radix, places)) == pairs(t, radix, places.len() / 2),
    decreases places.len(),
{
    if places.len() > 0 {
        let m = places.len() / 2;
        let p = (m - 1) as nat;
        let one_less = places.drop_last();
        let less = one_less.drop_last();
        assert forall|k: int| 0 <= k < less.len() implies (#[trigger] less[k]).0 == k && less[k].1
            == power(
            radix,
            (if k % 2 == 0 {
                k + 1
            } else {
                k - 1
            }) as nat,
        ) by {
            assert(less[k] == places[k]);
        }
        lemma_paired(t, radix, less);
        let all = products(t, radix, places);
        assert(all.drop_last() =~= products(t, radix, one_less));
        assert(products(t, radix, one_less).drop_last() =~= products(t, radix, less));
        let (a, b, w) = (
            value_at(t, (2 * p) as int, radix),
            value_at(t, (2 * p + 1) as int, radix),
            power(radix, 2 * p),
        );
        assert(places[(2 * p) as int].0 == 2 * p);
        assert(places[(2 * p + 1) as int].0 == 2 * p + 1);
        assert((2 * p) % 2 == 0 && (2 * p + 1) % 2 == 1);
        assert(places[(2 * p) as int].1 == power(radix, 2 * p + 1));
        assert(places[(2 * p + 1) as int].1 == w);
        assert(power(radix, 2 * p + 1) == w * radix);
        assert(a * (w * radix) + b * w == (a * radix + b) * w) by (nonlinear_arith);
        assert(summed(all) == summed(products(t, radix, one_less)) + all.last());
        assert(summed(products(t, radix, one_less)) == summed(products(t, radix, less)) + products(
            t,
            radix,
            one_less,
        ).last());
    }
}

/// The greatest weight is at `top`; each other is at most a base below it.
spec fn topped(places: Seq<(i64, i64)>, radix: int, top: int) -> bool {
    &&& 0 <= top < places.len()
    &&& forall|k: int|
        0 <= k < places.len() && k != top ==> (#[trigger] places[k]).1 * radix <= places[top].1
}

/// What a pair of a place and its weight is worth.
spec fn pair_value(place: (i64, i64)) -> Value {
    Value::List(seq![Value::Int(place.0 as int), Value::Int(place.1 as int)])
}

spec fn pair_values(places: Seq<(i64, i64)>) -> Seq<Value> {
    places.map_values(|p: (i64, i64)| pair_value(p))
}

/// What a place of digits is worth.
spec fn product_of(d: Text, radix: int) -> spec_fn(Value) -> Value {
    |x: Value|
        match x {
            Value::List(p) => int_value(value_at(d, p[0]->Int_0, radix) * p[1]->Int_0),
            _ => Value::Missing,
        }
}

proof fn lemma_all_present(of: Seq<Value>)
    requires
        forall|i: int| 0 <= i < of.len() ==> !(#[trigger] of[i] is Missing),
    ensures
        there_are(of) == of,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let less = of.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies !(#[trigger] less[i] is Missing) by {
            assert(less[i] == of[i]);
        }
        lemma_all_present(less);
        assert(less.push(of.last()) =~= of);
        assert(!(of[of.len() - 1] is Missing));
    }
}

/// Every product fits where that of the greatest weight does.
proof fn lemma_products_fit(d: Text, radix: int, places: Seq<(i64, i64)>, top: int)
    requires
        2 <= radix <= 36,
        placed_well(places),
        topped(places, radix, top),
        fits(value_at(d, places[top].0 as int, radix) * places[top].1),
    ensures
        all_fit(d, radix, places),
{
    lemma_values(d, radix);
    assert forall|k: int| 0 <= k < places.len() implies fits(
        #[trigger] products(d, radix, places)[k],
    ) by {
        if k != top {
            let (v, w, most) = (
                value_at(d, places[k].0 as int, radix),
                places[k].1 as int,
                places[top].1 as int,
            );
            assert(0 <= v * w <= most) by (nonlinear_arith)
                requires
                    0 <= v < radix,
                    w >= 0,
                    w * radix <= most,
            ;
        }
    }
}

/// A sum of products is no less than any of them.
proof fn lemma_summed_least(of: Seq<int>, at: int)
    requires
        0 <= at < of.len(),
        forall|k: int| 0 <= k < of.len() ==> #[trigger] of[k] >= 0,
    ensures
        summed(of) >= of[at],
        summed(of) >= 0,
    decreases of.len(),
{
    let less = of.drop_last();
    assert forall|k: int| 0 <= k < less.len() implies #[trigger] less[k] >= 0 by {
        assert(less[k] == of[k]);
    }
    assert(of.last() >= 0) by {
        assert(of[of.len() - 1] >= 0);
    }
    if at < less.len() {
        lemma_summed_least(less, at);
        assert(less[at] == of[at]);
    } else if less.len() > 0 {
        lemma_summed_least(less, 0);
    } else {
        assert(summed(less) == 0);
    }
}

proof fn lemma_products_none(d: Text, radix: int, places: Seq<(i64, i64)>, top: int)
    requires
        2 <= radix <= 36,
        placed_well(places),
        0 <= top < places.len(),
    ensures
        0 <= summed(products(d, radix, places)),
        value_at(d, places[top].0 as int, radix) * places[top].1 <= summed(
            products(d, radix, places),
        ),
{
    lemma_values(d, radix);
    let of = products(d, radix, places);
    assert forall|k: int| 0 <= k < of.len() implies #[trigger] of[k] >= 0 by {
        let (v, w) = (value_at(d, places[k].0 as int, radix), places[k].1 as int);
        assert(v * w >= 0) by (nonlinear_arith)
            requires
                v >= 0,
                w >= 0,
        ;
    }
    lemma_summed_least(of, top);
}

// ---- Calls
/// The functions here that are called with no option.
spec fn unoptioned(name: Text) -> Option<means::Function> {
    if name == "index_of"@ {
        Some(means::Function::IndexOf)
    } else if name == "multiply"@ {
        Some(means::Function::Multiply)
    } else if name == "reverse"@ {
        Some(means::Function::Reverse)
    } else if name == "list_sum"@ {
        Some(means::Function::ListSum)
    } else {
        None
    }
}

proof fn lemma_unoptioned(name: Text, args: formal::Json, x: means::Term)
    requires
        unoptioned(name) is Some,
        says_term(call_json(name, args), x),
    ensures
        x matches means::Term::Call(f, xs, false) && Some(f) == unoptioned(name),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part" "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size" "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and" "bit_or" "bit_xor" "sin" "cos" "tan" "asin" "acos" "atan" "exp" "atan2" "type_of" "index_of" "slice"];
    lemma_calls(name, args);
    let deep = lemma_called(call_json(name, args), name, args, x);
    reveal(form::function_form);
}

/// Those calls of values that are there give what the functions do.
#[verifier::spinoff_prover]
proof fn lemma_index_out(e: Env, s: Text, what: Text, at: nat)
    requires
        find(s, what, 0) == Some(at),
        fits(at as int),
    ensures
        comes_out(
            e,
            means::Function::IndexOf,
            seq![Value::Str(s), Value::Str(what)],
            Value::Int(at as int),
        ),
{
    hide(find);
    hide(listed);
    let args = seq![Value::Str(s), Value::Str(what)];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::IndexOf, args, false, inner) == Ok::<Value, Stop>(
            Value::Int(at as int),
        ) by {
        reveal(call);
        reveal(function);
        assert(!some_missing(args));
        assert(!some_list(args, 0));
    }
}

/// What `multiply` gives of two values.
proof fn lemma_multiply_function(
    e: Env,
    a: Value,
    b: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    ensures
        function(e, means::Function::Multiply, seq![a, b], inner) == Ok::<Value, Stop>(
            number::arithmetic(number::Operation::Multiply, a, b),
        ),
{
    hide(number::arithmetic);
    reveal(function);
}

#[verifier::spinoff_prover]
proof fn lemma_multiply_out(e: Env, a: int, b: int)
    ensures
        comes_out(
            e,
            means::Function::Multiply,
            seq![Value::Int(a), Value::Int(b)],
            int_value(a * b),
        ),
{
    let args = seq![Value::Int(a), Value::Int(b)];
    assert(number::arithmetic(number::Operation::Multiply, args[0], args[1]) == int_value(a * b))
        by {
        assert(number::operand(Value::Int(a)) == Some(Value::Int(a)));
        assert(number::operand(Value::Int(b)) == Some(Value::Int(b)));
    }
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::Multiply, args, false, inner) == Ok::<Value, Stop>(
            int_value(a * b),
        ) by {
        reveal(call);
        let own = args.map_values(|v: Value| one(v));
        assert(own =~= args);
        assert(!some_missing(args));
        assert(!some_list(args, 0));
        lemma_multiply_function(e, args[0], args[1], inner);
        assert(seq![args[0], args[1]] =~= args);
    }
}

proof fn lemma_reverse_out(e: Env, s: Text)
    ensures
        comes_out(e, means::Function::Reverse, seq![Value::Str(s)], Value::Str(s.reverse())),
{
    let args = seq![Value::Str(s)];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::Reverse, args, false, inner) == Ok::<Value, Stop>(
            Value::Str(s.reverse()),
        ) by {
        reveal(call);
        reveal(function);
        let own = args.map_values(|v: Value| one(v));
        assert(own =~= args);
        assert(!some_missing(args));
        assert(!some_list(args, 0));
    }
}

proof fn lemma_sum_out(e: Env, v: Value)
    requires
        v is List,
    ensures
        comes_out(e, means::Function::ListSum, seq![v], list_sum(v->List_0)),
{
    let args = seq![v];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::ListSum, args, false, inner) == Ok::<Value, Stop>(
            list_sum(v->List_0),
        ) by {
        reveal(call);
        reveal(function);
        assert(!some_missing(args));
    }
}

proof fn lemma_get_out(e: Env, items: Seq<Value>, n: int)
    requires
        fits(n),
        0 <= n,
    ensures
        comes_out(
            e,
            means::Function::Get,
            seq![Value::List(items), Value::Int(n)],
            if n < items.len() {
                items[n]
            } else {
                Value::Missing
            },
        ),
{
    let args = seq![Value::List(items), Value::Int(n)];
    let out = if n < items.len() {
        items[n]
    } else {
        Value::Missing
    };
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::Get, args, false, inner) == Ok::<Value, Stop>(out) by {
        reveal(call);
        reveal(function);
        assert(!some_missing(args));
        assert(one(Value::Int(n)) == Value::Int(n));
        assert(whole(Value::Int(n)) == Some(n)) by {
            assert(fraction(Value::Int(n)) == (n, 1int));
        }
        assert(listed(Value::List(items)) == items);
    }
}

/// The text from one character on.
pub(super) open spec fn from_on_of(v: Value, from: int) -> Value {
    match v {
        Value::Str(s) => Value::Str(
            if from <= s.len() {
                s.skip(from)
            } else {
                Seq::empty()
            },
        ),
        _ => Value::Missing,
    }
}

pub(super) proof fn lemma_skip_out(e: Env, v: Value, from: int)
    requires
        v is Str || v is Missing,
        0 <= from,
        fits(from),
    ensures
        comes_out(
            e,
            means::Function::Substring { unit: means::Choice::Set(Unit::Char) },
            seq![v, Value::Int(from)],
            from_on_of(v, from),
        ),
{
    hide(between);
    hide(length);
    let f = means::Function::Substring { unit: means::Choice::Set(Unit::Char) };
    let args = seq![v, Value::Int(from)];
    if let Value::Str(t) = v {
        lemma_rest(t, from);
    }
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, args, false, inner) == Ok::<Value, Stop>(from_on_of(v, from)) by {
        reveal(call);
        let own = args.map_values(|v: Value| one(v));
        assert(own =~= args);
        if v is Missing {
            assert(own[0] is Missing);
            assert(some_missing(own));
        } else {
            let t = v->Str_0;
            assert(!some_missing(own));
            assert(!some_list(own, 0));
            reveal(function);
            assert(taken(e, means::Choice::Set(Unit::Char)) == Unit::Char);
            assert(group_text(as_text(args[0])) == t);
            assert(whole(args[1]) == Some(from)) by {
                assert(fraction(Value::Int(from)) == (from, 1int));
            }
        }
    }
}

/// From one character up to the end there is what is left.
proof fn lemma_rest(t: Text, from: int)
    requires
        0 <= from,
    ensures
        length(t, Unit::Char) == t.len(),
        between(t, Unit::Char, from, t.len() as int) == from_on_of(Value::Str(t), from)->Str_0,
{
    lemma_char_length(t);
    if from <= t.len() {
        lemma_between(t, from, t.len() as int);
        assert(t.subrange(from, t.len() as int) =~= t.skip(from));
    } else {
        lemma_between_after(t, from, t.len() as int);
    }
}

/// A text has as many characters as it is long.
pub(super) proof fn lemma_char_length(t: Text)
    ensures
        length(t, Unit::Char) == t.len(),
    decreases t.len(),
{
    if t.len() > 0 {
        lemma_char_length(t.drop_last());
    }
}

proof fn lemma_between_after(t: Text, start: int, stop: int)
    requires
        start > t.len(),
    ensures
        between(t, Unit::Char, start, stop) == Seq::<char>::empty(),
    decreases t.len(),
{
    if t.len() > 0 {
        lemma_between_after(t.drop_last(), start, stop);
        lemma_char_length(t.drop_last());
    } else {
        assert(t =~= Seq::<char>::empty());
    }
}

/// Noughts trimmed from the start leave nothing where each is one, else start at another.
proof fn lemma_noughts(t: Text)
    ensures
        ({
            let cut = trimmed_start(t, among("0"@));
            &&& cut.len() <= t.len()
            &&& cut.len() == 0 <==> (forall|i: int| 0 <= i < t.len() ==> #[trigger] t[i] == '0')
            &&& cut.len() > 0 ==> cut[0] != '0'
            &&& forall|i: int|
                0 <= i < cut.len() ==> #[trigger] cut[i] == t[t.len() - cut.len() + i]
        }),
    decreases t.len(),
{
    reveal_strlit("0");
    assert("0"@ =~= seq!['0']);
    let f = among("0"@);
    assert forall|c: char| #[trigger] f(c) <==> c == '0' by {
        if c == '0' {
            assert("0"@[0] == c);
        }
    }
    if t.len() > 0 && f(t[0]) {
        let later = t.skip(1);
        lemma_noughts(later);
        let cut = trimmed_start(later, f);
        assert forall|i: int| 0 <= i < cut.len() implies #[trigger] cut[i] == t[t.len() - cut.len()
            + i] by {
            assert(cut[i] == later[later.len() - cut.len() + i]);
        }
        if cut.len() == 0 {
            assert forall|i: int| 0 <= i < t.len() implies #[trigger] t[i] == '0' by {
                if i > 0 {
                    assert(later[i - 1] == t[i]);
                }
            }
        }
        if forall|i: int| 0 <= i < t.len() ==> #[trigger] t[i] == '0' {
            assert forall|i: int| 0 <= i < later.len() implies #[trigger] later[i] == '0' by {
                assert(t[i + 1] == later[i]);
            }
        }
    }
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// An open value: the number is past what the page says.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope| #[trigger] worth(w, r, s, (w.env.opened)(open_name("parse_int_range"@)).value),
    )]
    fn past_range(&self, at: ByteSpan) -> Term {
        let why = self.unknown("parse_int_range");
        let unsaid = Term::any(&why);
        proof_decl! { let ghost bare = unsaid; }
        let r = term(&self.s, unsaid, at);
        proof! {
            reveal_strlit("parse_int_range");
            assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, (w.env.opened)(open_name("parse_int_range"@)).value) by {
                let x = (w.env.opened)(open_name("parse_int_range"@)).value;
                assert forall|m: means::Term| #[trigger] says_term(r.formal(), m) implies gives(w, m, s, x) by {
                    assert(says_term(bare.formal(), m));
                    lemma_any_value(w, m->Open_0, s);
                }
            }
        }
        r
    }

    /// A call of a function with no option.
    #[verus_spec(r =>
        requires
            unoptioned(name@) is Some,
        ensures
            made_call(r, unoptioned(name@)->0, args@),
    )]
    fn unoptioned_call(&self, name: &str, args: Vec<Term>, at: ByteSpan) -> Term {
        proof_decl! { let ghost given = args@; }
        let made = Term::call(name, args);
        proof_decl! { let ghost first = made; }
        let r = term(&self.s, made, at);
        proof! {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
            x matches means::Term::Call(g, xs, false) && g == unoptioned(name@)->0
                && terms_say(each(given), xs)) by {
                assert(says_term(first.formal(), x));
                lemma_unoptioned(name@, each(given), x);
            }
        }
        r
    }

    /// An element of the list that a mapping is at.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope| s.elements.contains_key(name@) ==> #[trigger] worth(w, r, s, s.elements[name@]),
    )]
    fn bound_element(&self, name: &str, at: ByteSpan) -> Term {
        let made = Term::element(name);
        proof_decl! { let ghost first = made; }
        let r = term(&self.s, made, at);
        proof! {
            assert forall|w: World, s: Scope| s.elements.contains_key(name@) implies #[trigger] worth(w, r, s, s.elements[name@]) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, s.elements[name@]) by {
                    assert(says_term(first.formal(), x));
                    lemma_plain_gives(w, x, s, s.elements[name@]);
                }
            }
        }
        r
    }

    /// The item of a list at a place.
    #[verus_spec(r =>
        requires
            n >= 0,
        ensures
            forall|w: World, s: Scope, items: Seq<Value>| #![trigger worth(w, of, s, Value::List(items))]
                worth(w, of, s, Value::List(items)) ==> worth(w, r, s, if n < items.len() {
                    items[n as int]
                } else {
                    Value::Missing
                }),
    )]
    fn item_at(&self, of: Term, n: i64, at: ByteSpan) -> Term {
        proof_decl! { let ghost list = of; }
        let place = self.whole(n, at);
        proof_decl! { let ghost index = place; }
        let args = vec![of, place];
        proof_decl! { let ghost given = args@; }
        let made = plain_call("get", args);
        proof_decl! { let ghost first = made; }
        let r = term(&self.s, made, at);
        proof! {
            reveal_strlit("get");
            reveal_strlit("split");
            reveal_strlit("join");
            reveal_strlit("size");
            reveal_strlit("list");
            assert(bare("get"@) == Some(means::Function::Get));
            assert(made_call(r, means::Function::Get, given)) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies says_term(first.formal(), x) by {}
            }
            assert forall|w: World, s: Scope, items: Seq<Value>| #![trigger worth(w, list, s, Value::List(items))]
                worth(w, list, s, Value::List(items)) implies worth(w, r, s, if n < items.len() {
                    items[n as int]
                } else {
                    Value::Missing
                }) by {
                let values = seq![Value::List(items), Value::Int(n as int)];
                assert(worth(w, index, s, Value::Int(n as int)));
                assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], s, values[i]) by {}
                lemma_get_out(w.env, items, n as int);
                lemma_call_worth(w, r, means::Function::Get, given, s, values, if n < items.len() {
                    items[n as int]
                } else {
                    Value::Missing
                });
            }
        }
        r
    }

    /// A text from one character on.
    #[verus_spec(r =>
        requires
            from >= 0,
        ensures
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, *text, s, v)]
                worth(w, *text, s, v) && (v is Str || v is Missing) ==> worth(w, r, s, from_on_of(v, from as int)),
    )]
    pub(super) fn rest_from(&self, text: &Term, from: i64, at: ByteSpan) -> Term {
        let copy = text.again();
        proof_decl! { let ghost same = copy; }
        let place = self.whole(from, at);
        proof_decl! { let ghost index = place; }
        let args = vec![copy, place];
        proof_decl! { let ghost given = args@; }
        let first = Term::call("substring", args);
        proof_decl! { let ghost before = first.formal(); }
        let made = first.with("unit", TextUnit::Char);
        proof_decl! { let ghost cut = made; }
        let r = term(&self.s, made, at);
        proof! {
            assert(given =~= seq![same, index]);
            lemma_substring_node(before, cut, given);
            let f = means::Function::Substring { unit: means::Choice::Set(Unit::Char) };
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, *text, s, v)]
                worth(w, *text, s, v) && (v is Str || v is Missing) implies worth(w, r, s, from_on_of(v, from as int)) by {
                let values = seq![v, Value::Int(from as int)];
                assert(worth(w, same, s, v));
                assert(worth(w, index, s, Value::Int(from as int)));
                assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], s, values[i]) by {}
                lemma_skip_out(w.env, v, from as int);
                lemma_call_worth(w, cut, f, given, s, values, from_on_of(v, from as int));
            }
        }
        r
    }

    /// The product of the digit of a text at a place and a weight.
    #[verus_spec(r =>
        requires
            2 <= radix <= 36,
        ensures
            forall|w: World, s: Scope, d: Text, at_: int, weight: int|
                #![trigger worth(w, digits, s, Value::Str(d)), worth(w, place, s, Value::Int(at_)), worth(w, by, s, Value::Int(weight))]
                worth(w, digits, s, Value::Str(d)) && worth(w, place, s, Value::Int(at_)) && worth(w, by, s, Value::Int(weight))
                    && 0 <= at_ < 0x7fff_ffff && lowered_digits(d, radix as int)
                    ==> worth(w, r, s, int_value(value_at(d, at_, radix as int) * weight)),
    )]
    fn digit_product(&self, digits: Term, place: Term, by: Term, radix: u8, at: ByteSpan) -> Term {
        proof! { lemma_alphabet(); }
        proof_decl! { let ghost (text, index, factor) = (digits, place, by); }
        let one = self.whole(1, at);
        proof_decl! { let ghost single = one; }
        let cut_args = vec![digits, place, one];
        proof_decl! { let ghost cut_given = cut_args@; }
        let first = Term::call("substring", cut_args);
        proof_decl! { let ghost before = first.formal(); }
        let made = first.with("unit", TextUnit::Char);
        proof_decl! { let ghost cut_ = made; }
        let digit = term(&self.s, made, at);
        proof_decl! { let ghost one_digit = digit; }
        let letters_ = Term::text(DIGITS.substring_char(0, usize::from(radix)));
        proof_decl! { let ghost written = letters_; }
        let letters_ = term(&self.s, letters_, at);
        proof_decl! { let ghost all = letters_; }
        let find_args = vec![letters_, digit];
        proof_decl! { let ghost find_given = find_args@; }
        let value = self.unoptioned_call("index_of", find_args, at);
        proof_decl! { let ghost valued = value; }
        let times_args = vec![value, by];
        proof_decl! { let ghost times_given = times_args@; }
        let r = self.unoptioned_call("multiply", times_args, at);
        proof! {
            letters!["index_of" "multiply" "reverse" "list_sum"];
            lemma_alphabet();
            assert(cut_given =~= seq![text, index, single]);
            lemma_substring_node(before, cut_, cut_given);
            let f = means::Function::Substring { unit: means::Choice::Set(Unit::Char) };
            assert forall|w: World, s: Scope, d: Text, at_: int, weight: int|
                #![trigger worth(w, text, s, Value::Str(d)), worth(w, index, s, Value::Int(at_)), worth(w, factor, s, Value::Int(weight))]
                worth(w, text, s, Value::Str(d)) && worth(w, index, s, Value::Int(at_)) && worth(w, factor, s, Value::Int(weight))
                    && 0 <= at_ < 0x7fff_ffff && lowered_digits(d, radix as int)
                    implies worth(w, r, s, int_value(value_at(d, at_, radix as int) * weight)) by {
                let v = Value::Str(d);
                let part = Value::Str(between(d, Unit::Char, at_, at_ + 1));
                let cut_values = seq![v, Value::Int(at_), Value::Int(1)];
                assert(worth(w, single, s, Value::Int(1)));
                assert forall|i: int| 0 <= i < cut_given.len() implies worth(w, #[trigger] cut_given[i], s, cut_values[i]) by {}
                lemma_substring_out(w.env, v, at_, 1);
                assert(cut(v, at_, 1) == part);
                lemma_call_worth(w, cut_, f, cut_given, s, cut_values, part);
                assert(worth(w, one_digit, s, part));
                lemma_found(d, at_, radix as int);
                let k = value_at(d, at_, radix as int);
                let base = alphabet(radix as int);
                crate::told::lemma_text_worth(w, written, s, base);
                assert(worth(w, all, s, Value::Str(base)));
                let find_values = seq![Value::Str(base), part];
                assert forall|i: int| 0 <= i < find_given.len() implies worth(w, #[trigger] find_given[i], s, find_values[i]) by {}
                lemma_index_out(w.env, base, part->Str_0, k as nat);
                assert(find_values =~= seq![Value::Str(base), Value::Str(part->Str_0)]);
                lemma_call_worth(w, valued, means::Function::IndexOf, find_given, s, find_values, Value::Int(k));
                let times_values = seq![Value::Int(k), Value::Int(weight)];
                assert forall|i: int| 0 <= i < times_given.len() implies worth(w, #[trigger] times_given[i], s, times_values[i]) by {}
                lemma_multiply_out(w.env, k, weight);
                lemma_call_worth(w, r, means::Function::Multiply, times_given, s, times_values, int_value(k * weight));
            }
        }
        r
    }

    /// The list of the places and their weights.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::List(pair_values(places@))),
    )]
    fn places_list(&self, places: &[(i64, i64)], at: ByteSpan) -> Term {
        let mut pairs_: Vec<Term> = Vec::new();
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= places.len(),
                pairs_@.len() == i,
                forall|w: World, s: Scope, k: int| 0 <= k < i ==> #[trigger] worth(w, pairs_@[k], s, pair_value(places@[k])),
            decreases places.len() - i,
        ))]
        while i < places.len() {
            let (place, weight) = places[i];
            let x = self.whole(place, at);
            let y = self.whole(weight, at);
            proof_decl! { let ghost (a, b) = (x, y); }
            let of = vec![x, y];
            proof_decl! { let ghost given = of@; }
            let made = plain_call("list", of);
            proof_decl! { let ghost first = made; }
            let pair = term(&self.s, made, at);
            proof_decl! { let ghost before = pairs_@; let ghost one_pair = pair; }
            proof! {
                reveal_strlit("get");
                reveal_strlit("split");
                reveal_strlit("join");
                reveal_strlit("size");
                reveal_strlit("list");
                assert(bare("list"@) == Some(means::Function::List));
                assert(made_call(one_pair, means::Function::List, given)) by {
                    assert forall|t: means::Term| #[trigger] says_term(one_pair.formal(), t) implies says_term(first.formal(), t) by {}
                }
                assert forall|w: World, s: Scope| #[trigger] worth(w, one_pair, s, pair_value(places@[i as int])) by {
                    let values = seq![Value::Int(place as int), Value::Int(weight as int)];
                    assert(worth(w, a, s, Value::Int(place as int)));
                    assert(worth(w, b, s, Value::Int(weight as int)));
                    assert forall|j: int| 0 <= j < given.len() implies worth(w, #[trigger] given[j], s, values[j]) by {}
                    lemma_all_present(values);
                    lemma_list(w.env, values);
                    lemma_call_worth(w, one_pair, means::Function::List, given, s, values, Value::List(values));
                }
            }
            pairs_.push(pair);
            proof! {
                assert forall|w: World, s: Scope, k: int| 0 <= k < i + 1 implies #[trigger] worth(w, pairs_@[k], s, pair_value(places@[k])) by {
                    if k < i {
                        assert(pairs_@[k] == before[k]);
                    }
                }
            }
            i += 1;
        }
        proof_decl! { let ghost given = pairs_@; }
        let made = plain_call("list", pairs_);
        proof_decl! { let ghost first = made; }
        let r = term(&self.s, made, at);
        proof! {
            reveal_strlit("get");
            reveal_strlit("split");
            reveal_strlit("join");
            reveal_strlit("size");
            reveal_strlit("list");
            assert(bare("list"@) == Some(means::Function::List));
            assert(made_call(r, means::Function::List, given)) by {
                assert forall|t: means::Term| #[trigger] says_term(r.formal(), t) implies says_term(first.formal(), t) by {}
            }
            assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::List(pair_values(places@))) by {
                let values = pair_values(places@);
                assert forall|j: int| 0 <= j < given.len() implies worth(w, #[trigger] given[j], s, values[j]) by {}
                lemma_all_present(values);
                lemma_list(w.env, values);
                lemma_call_worth(w, r, means::Function::List, given, s, values, Value::List(values));
            }
        }
        r
    }

    /// The products of the digits at the places, in a list, where each fits.
    #[expect(clippy::too_many_lines, reason = "most of it is the proof")]
    #[verus_spec(r =>
        requires
            2 <= radix <= 36,
            places@.len() > 0,
            placed_well(places@),
        ensures
            forall|w: World, s: Scope, d: Text| #![trigger worth(w, digits, s, Value::Str(d))]
                worth(w, digits, s, Value::Str(d)) && lowered_digits(d, radix as int) && all_fit(d, radix as int, places@)
                    ==> worth(w, r, s, int_value(summed(products(d, radix as int, places@)))),
    )]
    fn summed_places(&self, digits: Term, radix: u8, places: &[(i64, i64)], at: ByteSpan) -> Term {
        proof_decl! { let ghost text = digits; }
        // The digits are bound by a list of one: what stands inside a mapping reads elements.
        let held = self.bound_element("$text", at);
        let first_of_pair = self.bound_element("$place", at);
        let second_of_pair = self.bound_element("$place", at);
        proof_decl! { let ghost (h, p0, p1) = (held, first_of_pair, second_of_pair); }
        let place = self.item_at(first_of_pair, 0, at);
        let weight = self.item_at(second_of_pair, 1, at);
        proof_decl! { let ghost (index, factor) = (place, weight); }
        let each_one = self.digit_product(held, place, weight, radix, at);
        proof_decl! { let ghost made_one = each_one; }
        let list = self.places_list(places, at);
        proof_decl! { let ghost listed_places = list; }
        let values = mapped(list, "$place", each_one);
        proof_decl! { let ghost all = values; }
        let sum_args = vec![values];
        proof_decl! { let ghost sum_given = sum_args@; }
        let sum = self.unoptioned_call("list_sum", sum_args, at);
        proof_decl! { let ghost total = sum; }
        let of = vec![digits];
        proof_decl! { let ghost of_given = of@; }
        let made = plain_call("list", of);
        proof_decl! { let ghost first = made; }
        let binding = term(&self.s, made, at);
        proof_decl! { let ghost bound = binding; }
        let outer = mapped(binding, "$text", sum);
        proof_decl! { let ghost whole_ = outer; }
        let outer = term(&self.s, outer, at);
        proof_decl! { let ghost mapped_ = outer; }
        let r = self.item_at(outer, 0, at);
        proof! {
            letters!["index_of" "multiply" "reverse" "list_sum" "get" "split" "join" "size" "list" "$text" "$place"];
            assert("$text"@ != "$place"@) by {
                assert("$text"@.len() == 5 && "$place"@.len() == 6);
            }
            assert(bare("list"@) == Some(means::Function::List));
            assert(made_call(bound, means::Function::List, of_given)) by {
                assert forall|t: means::Term| #[trigger] says_term(bound.formal(), t) implies says_term(first.formal(), t) by {}
            }
            assert forall|w: World, s: Scope, d: Text| #![trigger worth(w, text, s, Value::Str(d))]
                worth(w, text, s, Value::Str(d)) && lowered_digits(d, radix as int) && all_fit(d, radix as int, places@)
                    implies worth(w, r, s, int_value(summed(products(d, radix as int, places@)))) by {
                let v = Value::Str(d);
                let one_of = seq![v];
                assert forall|j: int| 0 <= j < of_given.len() implies worth(w, #[trigger] of_given[j], s, one_of[j]) by {}
                lemma_all_present(one_of);
                lemma_list(w.env, one_of);
                lemma_call_worth(w, bound, means::Function::List, of_given, s, one_of, Value::List(one_of));
                let inside = s.element(0, "$text"@, v);
                let pairs_of = pair_values(places@);
                assert(worth(w, listed_places, inside, Value::List(pairs_of)));
                let f = product_of(d, radix as int);
                assert forall|k: int| 0 <= k < pairs_of.len() implies worth(w, made_one, inside.element(0, "$place"@, #[trigger] pairs_of[k]), f(pairs_of[k])) by {
                    let pair = pairs_of[k];
                    let there = inside.element(0, "$place"@, pair);
                    let (a, b) = (places@[k].0 as int, places@[k].1 as int);
                    let items = seq![Value::Int(a), Value::Int(b)];
                    assert(pair == Value::List(items));
                    assert(there.elements.contains_key("$place"@) && there.elements["$place"@] == pair);
                    assert(there.elements.contains_key("$text"@) && there.elements["$text"@] == v);
                    assert(worth(w, h, there, v));
                    assert(worth(w, p0, there, pair));
                    assert(worth(w, p1, there, pair));
                    assert(worth(w, index, there, Value::Int(a)));
                    assert(worth(w, factor, there, Value::Int(b)));
                    assert(0 <= places@[k].0 < 0x7fff_ffff);
                }
                assert(listed(Value::List(pairs_of)) == pairs_of);
                lemma_mapped_worth(w, all, listed_places, "$place"@, made_one, inside, Value::List(pairs_of), f);
                let each_value = pairs_of.map_values(f);
                assert(each_value =~= numbers(d, radix as int, places@)) by {
                    assert forall|k: int| 0 <= k < pairs_of.len() implies #[trigger] each_value[k] == numbers(d, radix as int, places@)[k] by {
                        assert(fits(products(d, radix as int, places@)[k]));
                    }
                }
                assert forall|k: int| 0 <= k < each_value.len() implies !(#[trigger] each_value[k] is Missing) by {
                    assert(fits(products(d, radix as int, places@)[k]));
                }
                lemma_all_present(each_value);
                assert(over_each(Value::List(pairs_of), f) == Value::List(each_value));
                let found = list_sum(each_value);
                let sum_values = seq![Value::List(each_value)];
                assert forall|j: int| 0 <= j < sum_given.len() implies worth(w, #[trigger] sum_given[j], inside, sum_values[j]) by {}
                lemma_sum_out(w.env, Value::List(each_value));
                lemma_call_worth(w, total, means::Function::ListSum, sum_given, inside, sum_values, found);
                assert forall|k: int| 0 <= k < places@.len() implies fits(#[trigger] products(d, radix as int, places@)[k]) by {}
                lemma_list_sum(products(d, radix as int, places@));
                let out = int_value(summed(products(d, radix as int, places@)));
                assert(found == out);
                let g = |x: Value| found;
                assert forall|k: int| 0 <= k < one_of.len() implies worth(w, total, s.element(0, "$text"@, #[trigger] one_of[k]), g(one_of[k])) by {}
                assert(listed(Value::List(one_of)) == one_of);
                lemma_mapped_worth(w, whole_, bound, "$text"@, total, s, Value::List(one_of), g);
                let results = one_of.map_values(g);
                assert(results =~= seq![found]);
                reveal_with_fuel(Seq::filter, 2);
                let kept = there_are(results);
                assert(over_each(Value::List(one_of), g) == Value::List(kept));
                if found is Missing {
                    assert(kept.len() == 0) by {
                        assert(results.drop_last() =~= Seq::<Value>::empty());
                    }
                } else {
                    lemma_all_present(results);
                }
                assert(worth(w, mapped_, s, Value::List(kept))) by {
                    assert forall|t: means::Term| #[trigger] says_term(mapped_.formal(), t) implies gives(w, t, s, Value::List(kept)) by {
                        assert(says_term(whole_.formal(), t));
                    }
                }
            }
        }
        r
    }

    /// `parseInt()` of digits of a base at their places; the vendor's past 64 bits.
    #[verus_spec(r =>
        requires
            2 <= radix <= 36,
            placed_well(places@),
            topped(places@, radix as int, top as int),
        ensures
            forall|w: World, s: Scope, d: Text| #![trigger worth(w, *digits, s, Value::Str(d))]
                worth(w, *digits, s, Value::Str(d)) && lowered_digits(d, radix as int)
                    ==> worth(w, r, s, counted(w.env, summed(products(d, radix as int, places@)))),
    )]
    fn at_places(
        &self,
        digits: &Term,
        radix: u8,
        places: &[(i64, i64)],
        top: usize,
        at: ByteSpan,
    ) -> Term {
        let (place, weight) = places[top];
        let first = digits.again();
        let second = digits.again();
        let third = digits.again();
        proof_decl! { let ghost (a, b, c) = (first, second, third); }
        let x = self.whole(place, at);
        let y = self.whole(weight, at);
        proof_decl! { let ghost (index, factor) = (x, y); }
        let greatest = self.digit_product(first, x, y, radix, at);
        proof_decl! { let ghost top_one = greatest; }
        let there_top = present(&self.s, greatest, at);
        let sum = self.summed_places(second, radix, places, at);
        proof_decl! { let ghost total = sum; }
        let again = self.summed_places(third, radix, places, at);
        proof_decl! { let ghost copy_total = again; }
        let there_sum = present(&self.s, again, at);
        proof_decl! { let ghost (p, q) = (there_top, there_sum); }
        let past = self.past_range(at);
        let past_again = self.past_range(at);
        proof_decl! { let ghost (open_, open_again) = (past, past_again); }
        let inner = chosen_if(there_sum, sum, past);
        proof_decl! { let ghost kept = inner; }
        let r = chosen_if(there_top, inner, past_again);
        proof! {
            assert forall|w: World, s: Scope, d: Text| #![trigger worth(w, *digits, s, Value::Str(d))]
                worth(w, *digits, s, Value::Str(d)) && lowered_digits(d, radix as int)
                    implies worth(w, r, s, counted(w.env, summed(products(d, radix as int, places@)))) by {
                let v = Value::Str(d);
                let all = products(d, radix as int, places@);
                let n = summed(all);
                let big = value_at(d, place as int, radix as int) * weight;
                lemma_products_none(d, radix as int, places@, top as int);
                assert(worth(w, a, s, v) && worth(w, b, s, v) && worth(w, c, s, v));
                assert(worth(w, index, s, Value::Int(place as int)));
                assert(worth(w, factor, s, Value::Int(weight as int)));
                assert(0 <= places@[top as int].0 < 0x7fff_ffff && places@[top as int].1 >= 0);
                assert(worth(w, top_one, s, int_value(big)));
                lemma_values(d, radix as int);
                assert(big >= 0) by (nonlinear_arith)
                    requires
                        big == value_at(d, place as int, radix as int) * weight,
                        value_at(d, place as int, radix as int) >= 0,
                        weight >= 0,
                ;
                let unsaid = (w.env.opened)(open_name("parse_int_range"@)).value;
                assert(worth(w, open_, s, unsaid));
                assert(worth(w, open_again, s, unsaid));
                if fits(big) {
                    lemma_products_fit(d, radix as int, places@, top as int);
                    let m = int_value(n);
                    assert(worth(w, total, s, m));
                    assert(worth(w, copy_total, s, m));
                    assert(true_when(w, p, s, true));
                    assert(true_when(w, q, s, there(m)));
                    assert(worth(w, kept, s, if there(m) { m } else { unsaid }));
                } else {
                    assert(n > 0x7fff_ffff_ffff_ffff);
                    assert(true_when(w, p, s, false));
                }
            }
        }
        r
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// The weights of the places of a number in a base that 64 bits hold, the least first.
    #[expect(
        clippy::while_let_loop,
        reason = "the proof stands where the loop ends"
    )]
    #[verus_spec(r =>
        requires
            2 <= radix <= 36,
        ensures
            r@.len() > 0,
            r@.len() < 100,
            forall|k: int| 0 <= k < r@.len() ==> #[trigger] r@[k] == power(radix as int, k as nat),
            power(radix as int, r@.len()) > 0x7fff_ffff_ffff_ffff,
    )]
    fn weights(radix: u8) -> Vec<i64> {
        let base = i64::from(radix);
        let mut weights: Vec<i64> = vec![1];
        let mut last: i64 = 1;
        proof! {
            reveal_with_fuel(power, 2);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                2 <= base <= 36,
                base == radix as int,
                0 < weights@.len() < 64,
                last >= 1,
                last == power(base as int, (weights@.len() - 1) as nat),
                last >= power(2, (weights@.len() - 1) as nat),
                forall|k: int| 0 <= k < weights@.len() ==> #[trigger] weights@[k] == power(base as int, k as nat),
            ensures
                0 < weights@.len() < 64,
                forall|k: int| 0 <= k < weights@.len() ==> #[trigger] weights@[k] == power(base as int, k as nat),
                power(base as int, weights@.len()) > 0x7fff_ffff_ffff_ffff,
            decreases 64 - weights@.len(),
        ))]
        loop {
            proof_decl! { let ghost len = weights@.len(); }
            proof! {
                assert(power(base as int, len) == last * base);
            }
            let Some(more) = last.checked_mul(base) else {
                proof! {
                    assert(last * base >= 0) by (nonlinear_arith)
                        requires
                            last >= 1,
                            base >= 2,
                    ;
                }
                break;
            };
            proof! {
                assert(more == last * base);
                assert(last * base >= 2 * last) by (nonlinear_arith)
                    requires
                        last >= 1,
                        base >= 2,
                ;
                assert(power(2, len) == power(2, (len - 1) as nat) * 2);
                assert(more >= power(2, len));
                if len >= 63 {
                    lemma_power_grows(2, 63, len);
                    assert(power(2, 63) == 0x8000_0000_0000_0000int) by (compute);
                }
            }
            weights.push(more);
            last = more;
        }
        weights
    }
}

verus! {

/// Sixteen places of hexadecimal digits fit 64 bits.
proof fn lemma_sixteen(n: nat)
    requires
        n > 0,
        power(16, n) > 0x7fff_ffff_ffff_ffff,
        power(16, (n - 1) as nat) <= 0x7fff_ffff_ffff_ffff,
    ensures
        n == 16,
{
    assert(power(16, 15) == 0x1000_0000_0000_0000int) by (compute);
    assert(power(16, 16) == 0x1_0000_0000_0000_0000int) by (compute);
    if n < 16 {
        lemma_power_grows(16, n, 15);
    }
    if n > 16 {
        lemma_power_grows(16, 16, (n - 1) as nat);
    }
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// The places of the digits of a text turned round, each with its weight.
    #[expect(clippy::cast_possible_wrap, reason = "there are fewer than 100 places")]
    #[verus_spec(r =>
        requires
            2 <= radix <= 36,
            0 < weights@.len() < 100,
            forall|k: int| 0 <= k < weights@.len() ==> #[trigger] weights@[k] == power(radix as int, k as nat),
        ensures
            r@.len() == weights@.len(),
            straight(r@, radix as int),
            placed_well(r@),
            topped(r@, radix as int, r@.len() - 1),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the proof speaks of the base")
    )]
    fn straight_places(radix: u8, weights: &[i64]) -> Vec<(i64, i64)> {
        let mut places: Vec<(i64, i64)> = Vec::new();
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                2 <= radix <= 36,
                i <= weights.len(),
                weights@.len() < 100,
                places@.len() == i,
                forall|k: int| 0 <= k < weights@.len() ==> #[trigger] weights@[k] == power(radix as int, k as nat),
                forall|k: int| 0 <= k < i ==> (#[trigger] places@[k]).0 == k && places@[k].1 == weights@[k],
            decreases weights.len() - i,
        ))]
        while i < weights.len() {
            places.push((i as i64, weights[i]));
            i += 1;
        }
        proof! {
            let n = places@.len() as int;
            assert forall|k: int| 0 <= k < n implies 0 <= (#[trigger] places@[k]).0 < 0x7fff_ffff && places@[k].1 >= 0 by {
                lemma_power_grows(radix as int, k as nat, k as nat);
                assert(weights@[k] == power(radix as int, k as nat));
            }
            assert forall|k: int| 0 <= k < n implies (#[trigger] places@[k]).1 == power(radix as int, k as nat) by {
                assert(weights@[k] == power(radix as int, k as nat));
            }
            assert forall|k: int| 0 <= k < n && k != n - 1 implies (#[trigger] places@[k]).1 * radix <= places@[n - 1].1 by {
                lemma_power_grows(radix as int, (k + 1) as nat, (n - 1) as nat);
                assert(power(radix as int, (k + 1) as nat) == power(radix as int, k as nat) * radix);
                assert(weights@[k] == power(radix as int, k as nat));
                assert(weights@[n - 1] == power(radix as int, (n - 1) as nat));
            }
        }
        places
    }

    /// The places of pairs of hexadecimal digits, the first pair weighing least.
    #[expect(clippy::cast_possible_wrap, reason = "there are fewer than 100 places")]
    #[verus_spec(r =>
        requires
            weights@.len() == 16,
            forall|k: int| 0 <= k < 16 ==> #[trigger] weights@[k] == power(16, k as nat),
        ensures
            r@.len() == 16,
            paired(r@, 16),
            placed_well(r@),
            topped(r@, 16, 14),
    )]
    fn paired_places(weights: &[i64]) -> Vec<(i64, i64)> {
        let mut places: Vec<(i64, i64)> = Vec::new();
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= 16,
                i % 2 == 0,
                weights@.len() == 16,
                places@.len() == i,
                forall|k: int| 0 <= k < i ==> (#[trigger] places@[k]).0 == k && places@[k].1 == weights@[if k % 2 == 0 { k + 1 } else { k - 1 }],
            decreases 16 - i,
        ))]
        while i < 16 {
            places.push((i as i64, weights[i + 1]));
            places.push(((i + 1) as i64, weights[i]));
            i += 2;
        }
        proof! {
            assert forall|k: int| 0 <= k < 16 implies 0 <= (#[trigger] places@[k]).0 < 0x7fff_ffff && places@[k].1 >= 0 && places@[k].1 == power(16, (if k % 2 == 0 { k + 1 } else { k - 1 }) as nat) by {
                let j = if k % 2 == 0 { k + 1 } else { k - 1 };
                lemma_power_grows(16, j as nat, j as nat);
                assert(weights@[j] == power(16, j as nat));
            }
            assert forall|k: int| 0 <= k < 16 && k != 14 implies (#[trigger] places@[k]).1 * 16 <= places@[14].1 by {
                let j = if k % 2 == 0 { k + 1 } else { k - 1 };
                lemma_power_grows(16, (j + 1) as nat, 15);
                assert(power(16, (j + 1) as nat) == power(16, j as nat) * 16);
                assert(places@[14].1 == power(16, 15));
            }
        }
        places
    }

    /// The number that digits in lower case write, the first weighing most.
    #[verus_spec(r =>
        requires
            2 <= radix <= 36,
        ensures
            forall|w: World, s: Scope, t: Text| #![trigger worth(w, *digits, s, Value::Str(t))]
                worth(w, *digits, s, Value::Str(t)) && lowered_digits(t, radix as int)
                    ==> worth(w, r, s, counted(w.env, horner(t, radix as int))),
    )]
    fn big_endian(&self, digits: &Term, radix: u8, at: ByteSpan) -> Term {
        proof! { reveal_strlit("0"); }
        let weights = Self::weights(radix);
        let places = Self::straight_places(radix, &weights);
        let top = places.len() - 1;
        let cut = self.without_first(digits, "0", at);
        proof_decl! { let ghost left = cut; }
        #[expect(clippy::cast_possible_wrap, reason = "there are fewer than 100 places")]
        let past = self.rest_from(&cut, places.len() as i64, at);
        proof_decl! { let ghost rest = past; }
        let op = Op::Eq(None);
        let short = self.against_text(past, op, "", false, at);
        let args = vec![cut];
        proof_decl! { let ghost given = args@; }
        let turned = self.unoptioned_call("reverse", args, at);
        proof_decl! { let ghost round_ = turned; }
        let sum = self.at_places(&turned, radix, &places, top, at);
        let unsaid = self.past_range(at);
        proof_decl! { let ghost (fitting, total, open_) = (short, sum, unsaid); }
        let r = chosen_if(short, sum, unsaid);
        proof! {
            letters!["index_of" "multiply" "reverse" "list_sum" "0" ""];
            assert(""@ =~= Seq::<char>::empty());
            assert(meant(op) == means::Op::Eq);
            assert forall|w: World, s: Scope, t: Text| #![trigger worth(w, *digits, s, Value::Str(t))]
                worth(w, *digits, s, Value::Str(t)) && lowered_digits(t, radix as int)
                    implies worth(w, r, s, counted(w.env, horner(t, radix as int))) by {
                let base = radix as int;
                let n = places@.len() as int;
                let v = Value::Str(t);
                let c = trimmed_start(t, among("0"@));
                assert(worth(w, left, s, stripped(v, "0"@)));
                lemma_noughts(t);
                assert(lowered_digits(c, base)) by {
                    assert forall|i: int| 0 <= i < c.len() implies alphabet(base).contains(#[trigger] c[i]) by {
                        assert(c[i] == t[t.len() - c.len() + i]);
                    }
                }
                let after = from_on_of(Value::Str(c), n);
                assert(worth(w, rest, s, after));
                assert(true_when(w, fitting, s, text_is(after, means::Op::Eq, ""@)));
                assert(text_is(after, means::Op::Eq, ""@) <==> c.len() <= n) by {
                    if c.len() <= n {
                        assert(after->Str_0 =~= ""@);
                    } else {
                        assert(c.skip(n).len() > 0);
                    }
                }
                assert(forall|x: char| #[trigger] among("0"@)(x) <==> x == '0') by {
                    assert forall|x: char| #[trigger] among("0"@)(x) <==> x == '0' by {
                        assert("0"@ =~= seq!['0']);
                        if x == '0' {
                            assert("0"@[0] == x);
                        }
                    }
                }
                lemma_horner_zeros(t, base, among("0"@));
                lemma_horner(c, base);
                let back = c.reverse();
                let values = seq![Value::Str(c)];
                assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], s, values[i]) by {}
                lemma_reverse_out(w.env, c);
                lemma_call_worth(w, round_, means::Function::Reverse, given, s, values, Value::Str(back));
                assert(lowered_digits(back, base)) by {
                    assert forall|i: int| 0 <= i < back.len() implies alphabet(base).contains(#[trigger] back[i]) by {
                        assert(back[i] == c[c.len() - 1 - i]);
                    }
                }
                assert(worth(w, open_, s, (w.env.opened)(open_name("parse_int_range"@)).value));
                if c.len() <= n {
                    assert(worth(w, total, s, counted(w.env, summed(products(back, base, places@)))));
                    lemma_straight(back, base, places@);
                    lemma_weighted_past(back, base, c.len(), n as nat);
                } else {
                    lemma_values(back, base);
                    let last = c.len() - 1;
                    assert(back[last] == c[0]);
                    assert(value_at(back, last, base) > 0) by {
                        lemma_digit(c[0], base);
                        lemma_alphabet();
                        let of = alphabet(base);
                        assert(of.contains(c[0]));
                        let k = choose|k: int| 0 <= k < of.len() && of[k] == c[0];
                        assert(of[k] == DIGITS@[k]);
                        assert(digit_in(c[0], base) == Some(k));
                        assert(k != 0);
                    }
                    lemma_weighted_least(back, base, c.len(), last as nat);
                    lemma_power_grows(base, n as nat, last as nat);
                    assert(weights@.len() == n);
                    let (v_, p) = (value_at(back, last, base), power(base, last as nat));
                    assert(v_ * p >= p) by (nonlinear_arith)
                        requires
                            v_ >= 1,
                            p > 0,
                    ;
                }
            }
        }
        r
    }

    /// The number that pairs of hexadecimal digits in lower case write, the last pair first.
    #[expect(clippy::too_many_lines, reason = "most of it is the proof")]
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, t: Text| #![trigger worth(w, *digits, s, Value::Str(t))]
                worth(w, *digits, s, Value::Str(t)) && lowered_digits(t, 16)
                    ==> worth(w, r, s, if t.len() % 2 == 1 {
                        (w.env.opened)(open_name("parse_int_range"@)).value
                    } else {
                        counted(w.env, horner(swapped(t), 16))
                    }),
    )]
    fn little_endian(&self, digits: &Term, at: ByteSpan) -> Term {
        let weights = Self::weights(16);
        proof! {
            let n = weights@.len();
            assert(weights@[n - 1] == power(16, (n - 1) as nat));
            lemma_sixteen(n);
        }
        proof! { reveal_strlit("0"); }
        let places = Self::paired_places(&weights);
        let past = self.rest_from(digits, 16, at);
        proof_decl! { let ghost rest = past; }
        let cut = self.without_first(&past, "0", at);
        proof_decl! { let ghost left = cut; }
        let op = Op::Eq(None);
        let short = self.against_text(cut, op, "", false, at);
        let odd = self.odd_digits(digits, &past, at);
        let sum = self.at_places(digits, 16, &places, 14, at);
        let unsaid = self.past_range(at);
        let unpaired = self.past_range(at);
        proof_decl! { let ghost (fitting, lone, total, open_, open_again) = (short, odd, sum, unsaid, unpaired); }
        let held = chosen_if(odd, unpaired, sum);
        proof_decl! { let ghost kept = held; }
        let r = chosen_if(short, held, unsaid);
        proof! {
            letters!["0" ""];
            assert(""@ =~= Seq::<char>::empty());
            assert(meant(op) == means::Op::Eq);
            assert forall|w: World, s: Scope, t: Text| #![trigger worth(w, *digits, s, Value::Str(t))]
                worth(w, *digits, s, Value::Str(t)) && lowered_digits(t, 16)
                    implies worth(w, r, s, if t.len() % 2 == 1 {
                        (w.env.opened)(open_name("parse_int_range"@)).value
                    } else {
                        counted(w.env, horner(swapped(t), 16))
                    }) by {
                let v = Value::Str(t);
                let unsaid_ = (w.env.opened)(open_name("parse_int_range"@)).value;
                let after = from_on_of(v, 16);
                assert(worth(w, rest, s, after));
                let tail = after->Str_0;
                let c = trimmed_start(tail, among("0"@));
                assert(worth(w, left, s, stripped(after, "0"@)));
                assert(true_when(w, fitting, s, text_is(Value::Str(c), means::Op::Eq, ""@)));
                lemma_noughts(tail);
                assert(text_is(Value::Str(c), means::Op::Eq, ""@) <==> c.len() == 0) by {
                    if c.len() == 0 {
                        assert(c =~= ""@);
                    }
                }
                assert(worth(w, total, s, counted(w.env, summed(products(t, 16, places@)))));
                assert(worth(w, open_, s, unsaid_));
                assert(worth(w, open_again, s, unsaid_));
                lemma_values(t, 16);
                lemma_paired(t, 16, places@);
                let over = exists|i: int| 16 <= i && #[trigger] value_at(t, i, 16) > 0;
                if c.len() == 0 {
                    assert forall|i: int| 16 <= i implies #[trigger] value_at(t, i, 16) == 0 by {
                        if i < t.len() {
                            assert(tail =~= t.skip(16));
                            assert(tail[i - 16] == t[i]);
                            lemma_digit('0', 16);
                        }
                    }
                    assert forall|i: int| 16 <= i < t.len() implies #[trigger] t[i] == '0' by {
                        assert(tail =~= t.skip(16));
                        assert(tail[i - 16] == '0');
                    }
                    let odd_ = odd_of(t);
                    assert(true_when(w, lone, s, odd_));
                    assert(odd_ <==> t.len() % 2 == 1) by {
                        if t.len() > 16 {
                            assert(tail =~= t.skip(16));
                            assert forall|i: int| 0 <= i < tail.len() implies #[trigger] tail[i] == '0' by {}
                        }
                        lemma_odd(t);
                    }
                    if t.len() % 2 == 0 {
                        let m = t.len() / 2;
                        lemma_swapped_pairs(t, 16, m);
                        assert(pairs(t, 16, m) == pairs(t, 16, 8)) by {
                            if m <= 8 {
                                assert forall|i: int| 2 * m <= i implies #[trigger] value_at(t, i, 16) == 0 by {}
                                lemma_pairs_past(t, 16, m, 8);
                            } else {
                                lemma_pairs_past(t, 16, 8, m);
                            }
                        }
                        assert(places@.len() / 2 == 8);
                        assert(worth(w, kept, s, counted(w.env, horner(swapped(t), 16))));
                    } else {
                        assert(worth(w, kept, s, unsaid_));
                    }
                } else {
                    assert(tail =~= t.skip(16)) by {
                        assert(tail.len() > 0);
                    }
                    assert(c[0] == tail[tail.len() - c.len() + 0]);
                    let at_ = 16 + tail.len() - c.len();
                    assert(t[at_] == c[0]);
                    assert(alphabet(16).contains(t[at_]));
                    lemma_positive(t, at_, 16);
                    if t.len() % 2 == 0 {
                        let m = t.len() / 2;
                        lemma_swapped_pairs(t, 16, m);
                        lemma_pairs_least(t, 16, m, at_ as nat);
                        lemma_power_grows(16, 16, (2 * (at_ / 2)) as nat);
                        assert(power(16, 16) == 0x1_0000_0000_0000_0000int) by (compute);
                    }
                }
            }
        }
        r
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// Whether there is an odd number of digits, where those past sixteen are noughts.
    #[expect(clippy::too_many_lines, reason = "most of it is the proof")]
    #[verus_spec(r =>
        requires
            true,
        ensures
            forall|w: World, s: Scope, t: Text| #![trigger worth(w, *digits, s, Value::Str(t))]
                worth(w, *digits, s, Value::Str(t)) && worth(w, *past, s, from_on_of(Value::Str(t), 16)) ==> true_when(w, r, s, odd_of(t)),
    )]
    fn odd_digits(&self, digits: &Term, past: &Term, at: ByteSpan) -> Predicate {
        let copy = digits.again();
        proof_decl! { let ghost same = copy; }
        let args = vec![copy];
        proof_decl! { let ghost given = args@; }
        let first = Term::call("length", args);
        proof_decl! { let ghost before = first.formal(); }
        let made = first.with("unit", TextUnit::Char);
        proof_decl! { let ghost counting_ = made; }
        let long = term(&self.s, made, at);
        proof_decl! { let ghost counted_ = long; }
        let left_over = self.remainder(long, 2, at);
        proof_decl! { let ghost over = left_over; }
        let op = Op::Eq(None);
        let odd_length = self.against_text(left_over, op, "1", false, at);
        let tail = past.again();
        proof_decl! { let ghost same_tail = tail; }
        let op = Op::Eq(None);
        let none_past = self.against_text(tail, op, "", false, at);
        proof_decl! { let ghost (a, b) = (odd_length, none_past); }
        let few = both(&self.s, none_past, odd_length, at);
        let tail = past.again();
        proof_decl! { let ghost split_tail = tail; }
        let pair = Term::text("00");
        proof_decl! { let ghost pair_written = pair; }
        let pair = term(&self.s, pair, at);
        proof_decl! { let ghost pair_term = pair; }
        let split_args = vec![tail, pair];
        proof_decl! { let ghost split_given = split_args@; }
        let split_made = plain_call("split", split_args);
        proof_decl! { let ghost split_first = split_made; }
        let parts = term(&self.s, split_made, at);
        proof_decl! { let ghost parts_term = parts; }
        let nothing = Term::text("");
        proof_decl! { let ghost nothing_written = nothing; }
        let nothing = term(&self.s, nothing, at);
        proof_decl! { let ghost nothing_term = nothing; }
        let join_args = vec![parts, nothing];
        proof_decl! { let ghost join_given = join_args@; }
        let join_made = plain_call("join", join_args);
        proof_decl! { let ghost join_first = join_made; }
        let kept = term(&self.s, join_made, at);
        proof_decl! { let ghost kept_term = kept; }
        let op = Op::Eq(None);
        let one_left = self.against_text(kept, op, "", true, at);
        proof_decl! { let ghost (c, d) = (few, one_left); }
        let of = vec![few, one_left];
        proof_decl! { let ghost either = of@; }
        let r = any(&self.s, of, at);
        proof! {
            letters!["0" "" "1" "00" "get" "split" "join" "size" "list" "length"];
            assert(""@ =~= Seq::<char>::empty());
            assert(meant(op) == means::Op::Eq);
            assert(given =~= seq![same]);
            assert(bare("split"@) == Some(means::Function::Split));
            assert(bare("join"@) == Some(means::Function::Join)) by {
                assert("join"@[0] != "split"@[0]);
            }
            assert(made_call(parts_term, means::Function::Split, split_given)) by {
                assert forall|t: means::Term| #[trigger] says_term(parts_term.formal(), t) implies says_term(split_first.formal(), t) by {}
            }
            assert(made_call(kept_term, means::Function::Join, join_given)) by {
                assert forall|t: means::Term| #[trigger] says_term(kept_term.formal(), t) implies says_term(join_first.formal(), t) by {}
            }
            assert forall|w: World, s: Scope, t: Text| #![trigger worth(w, *digits, s, Value::Str(t))]
                worth(w, *digits, s, Value::Str(t)) && worth(w, *past, s, from_on_of(Value::Str(t), 16)) implies true_when(w, r, s, odd_of(t)) by {
                let v = Value::Str(t);
                let tail_ = if 16 <= t.len() { t.skip(16) } else { Seq::<char>::empty() };
                assert(from_on_of(v, 16) == Value::Str(tail_));
                assert(worth(w, same, s, v));
                assert(worth(w, same_tail, s, Value::Str(tail_)));
                assert(worth(w, split_tail, s, Value::Str(tail_)));
                crate::told::lemma_text_worth(w, pair_written, s, "00"@);
                assert(worth(w, pair_term, s, Value::Str("00"@)));
                crate::told::lemma_text_worth(w, nothing_written, s, ""@);
                assert(worth(w, nothing_term, s, Value::Str(""@)));
                let split_values = seq![Value::Str(tail_), Value::Str("00"@)];
                assert forall|i: int| 0 <= i < split_given.len() implies worth(w, #[trigger] split_given[i], s, split_values[i]) by {}
                let pieces = split(tail_, "00"@);
                let listed_pieces = Value::List(pieces.map_values(|s: Text| Value::Str(s)));
                lemma_split_out(w.env, tail_, "00"@);
                lemma_call_worth(w, parts_term, means::Function::Split, split_given, s, split_values, listed_pieces);
                let join_values = seq![listed_pieces, Value::Str(""@)];
                assert forall|i: int| 0 <= i < join_given.len() implies worth(w, #[trigger] join_given[i], s, join_values[i]) by {}
                let left_ = joined(pieces, ""@);
                lemma_join_out(w.env, pieces, ""@);
                lemma_call_worth(w, kept_term, means::Function::Join, join_given, s, join_values, Value::Str(left_));
                assert(true_when(w, d, s, !text_is(Value::Str(left_), means::Op::Eq, ""@)));
                assert(!text_is(Value::Str(left_), means::Op::Eq, ""@) <==> left_.len() != 0) by {
                    if left_.len() == 0 {
                        assert(left_ =~= ""@);
                    }
                }
                assert(true_when(w, b, s, text_is(Value::Str(tail_), means::Op::Eq, ""@)));
                assert(text_is(Value::Str(tail_), means::Op::Eq, ""@) <==> tail_.len() == 0) by {
                    if tail_.len() == 0 {
                        assert(tail_ =~= ""@);
                    }
                }
                let n = t.len() as int;
                lemma_char_length(t);
                lemma_length_worth(before, counting_, same, TextUnit::Char, w, s, v);
                let many = int_value(n);
                assert(worth(w, counted_, s, many));
                let rem = number::modulo(many, Value::Int(2), Whole::Floor);
                assert(worth(w, over, s, rem));
                let odd_one = text_is(rem, means::Op::Eq, "1"@);
                assert(true_when(w, a, s, odd_one));
                let few_ = tail_.len() == 0 && n % 2 == 1;
                if tail_.len() == 0 {
                    assert(fits(n));
                    lemma_halves(n);
                    reveal_with_fuel(decimal, 2);
                    assert(odd_one <==> n % 2 == 1) by {
                        assert("1"@ =~= seq!['1']);
                        assert(decimal(1) =~= seq!['1']);
                        assert(decimal(0) =~= seq!['0']);
                        assert(seq!['0'][0] != seq!['1'][0]);
                    }
                }
                assert(true_when(w, c, s, few_));
                let hold = seq![few_, left_.len() != 0];
                assert(each_when(w, either, s, hold));
                let some = exists|i: int| 0 <= i < hold.len() && hold[i];
                assert(some <==> (hold[0] || hold[1])) by {
                    if hold[0] || hold[1] {
                        let i: int = if hold[0] { 0 } else { 1 };
                        assert(0 <= i < hold.len() && hold[i]);
                    }
                }
                assert(true_when(w, r, s, some));
            }
        }
        r
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// Whether a text in lower case is digits of a base and nothing else, one at least.
    #[verus_spec(r =>
        requires
            2 <= radix <= 36,
        ensures
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, *text, s, v)]
                worth(w, *text, s, v) && (v is Str || v is Missing) ==> true_when(w, r, s,
                    v matches Value::Str(t) && t.len() > 0 && lowered_digits(t, radix as int)),
    )]
    fn only_of(&self, text: &Term, radix: u8, at: ByteSpan) -> Predicate {
        proof! { lemma_alphabet(); }
        let chars = DIGITS.substring_char(0, usize::from(radix));
        let rest = self.without_first(text, chars, at);
        proof_decl! { let ghost left = rest; }
        let op = Op::Eq(None);
        let none = self.against_text(rest, op, "", false, at);
        let copy = text.again();
        proof_decl! { let ghost same = copy; }
        let op = Op::Eq(None);
        let some = self.against_text(copy, op, "", true, at);
        proof_decl! { let ghost (x, y) = (none, some); }
        let r = both(&self.s, none, some, at);
        proof! {
            letters![""];
            assert(""@ =~= Seq::<char>::empty());
            assert(meant(op) == means::Op::Eq);
            assert(chars@ =~= alphabet(radix as int));
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, *text, s, v)]
                worth(w, *text, s, v) && (v is Str || v is Missing) implies true_when(w, r, s,
                    v matches Value::Str(t) && t.len() > 0 && lowered_digits(t, radix as int)) by {
                let u = stripped(v, chars@);
                assert(worth(w, left, s, u));
                assert(worth(w, same, s, v));
                assert(true_when(w, x, s, text_is(u, means::Op::Eq, ""@)));
                assert(true_when(w, y, s, !text_is(v, means::Op::Eq, ""@)));
                assert(true_when(w, r, s, text_is(u, means::Op::Eq, ""@) && !text_is(v, means::Op::Eq, ""@)));
                if let Value::Str(t) = v {
                    let f = among(chars@);
                    let cut_ = trimmed_start(t, f);
                    lemma_all_of(t, f);
                    assert(cut_.len() == 0 <==> lowered_digits(t, radix as int)) by {
                        if cut_.len() == 0 {
                            assert forall|i: int| 0 <= i < t.len() implies alphabet(radix as int).contains(#[trigger] t[i]) by {
                                assert(f(t[i]));
                            }
                        }
                        if lowered_digits(t, radix as int) {
                            assert forall|i: int| 0 <= i < t.len() implies f(#[trigger] t[i]) by {
                                assert(alphabet(radix as int).contains(t[i]));
                            }
                        }
                    }
                    assert(cut_.len() == 0 ==> cut_ =~= ""@);
                    assert(t.len() == 0 ==> t =~= ""@);
                }
            }
        }
        r
    }

    /// `parseInt()` of another base than 10 of a term; `boxed` where it is the vendor's.
    #[expect(clippy::too_many_lines, reason = "most of it is the proof")]
    #[verus_spec(r =>
        requires
            2 <= radix <= 36,
            radix != 10,
            little ==> radix == 16,
        ensures
            forall|w: World, s: Scope, v: Value, v0: Value|
                #![trigger worth(w, *read, s, v), worth(w, boxed, s, v0)]
                worth(w, *read, s, v) && one_string(v) && worth(w, boxed, s, v0) && vendors(w.env) ==> worth(w, r, s,
                    of_base(w.env, v, radix as int, little, v0)),
    )]
    pub(in crate::cql) fn parsed_base(
        &self,
        read: &Term,
        radix: u8,
        little: bool,
        boxed: Term,
        at: ByteSpan,
    ) -> Term {
        let copy = read.again();
        proof_decl! { let ghost same = copy; }
        let text = as_a(copy, Kind::Str, None);
        proof_decl! { let ghost spelled = text; }
        let sign = self.begins(&text, "-", at);
        let bad = if radix == 16 {
            self.begins(&text, "0X", at)
        } else {
            self.prefixed(&text, at)
        };
        let bare_text = if radix == 16 {
            let after_hash = self.begins(&text, "16#", at);
            let cut_hash = self.rest_from(&text, 3, at);
            let kept = text.again();
            proof_decl! { let ghost (hashed, three, plain) = (after_hash, cut_hash, kept); }
            let inner = chosen_if(after_hash, cut_hash, kept);
            proof_decl! { let ghost middle = inner; }
            let after_x = self.begins(&text, "0x", at);
            let cut_x = self.rest_from(&text, 2, at);
            proof_decl! { let ghost (crossed, two) = (after_x, cut_x); }
            let r = chosen_if(after_x, cut_x, inner);
            proof! {
                assert forall|w: World, s: Scope, t: Value| #![trigger worth(w, text, s, t)]
                    worth(w, text, s, t) && (t is Str || t is Missing) implies worth(w, r, s,
                        match t { Value::Str(of) => Value::Str(unprefixed_lower(of)), _ => Value::Missing }) by {
                    assert(one_string(t));
                    let x = text_is(t, means::Op::Prefix, "0x"@);
                    let h = text_is(t, means::Op::Prefix, "16#"@);
                    assert(true_when(w, crossed, s, x));
                    assert(true_when(w, hashed, s, h));
                    assert(worth(w, two, s, from_on_of(t, 2)));
                    assert(worth(w, three, s, from_on_of(t, 3)));
                    assert(worth(w, plain, s, t));
                    let m = if h { from_on_of(t, 3) } else { t };
                    assert(worth(w, middle, s, m));
                    assert(worth(w, r, s, if x { from_on_of(t, 2) } else { m }));
                    if let Value::Str(of) = t {
                        letters!["0x" "16#"];
                        if x {
                            assert(of.len() >= 2) by {
                                assert("0x"@.len() == 2);
                            }
                        }
                        if h {
                            assert(of.len() >= 3) by {
                                assert("16#"@.len() == 3);
                            }
                        }
                    }
                }
            }
            r
        } else {
            text.again()
        };
        proof_decl! { let ghost bare_ = bare_text; }
        let low = in_ascii_case(bare_text, false);
        proof_decl! { let ghost lowered = low; }
        let digits = self.only_of(&low, radix, at);
        let value = if little {
            self.little_endian(&low, at)
        } else {
            self.big_endian(&low, radix, at)
        };
        let nothing = Term::constant(Constant::Missing);
        proof_decl! { let ghost bare_nothing = nothing; }
        let nothing = term(&self.s, nothing, at);
        let unsaid = self.past_range(at);
        proof_decl! { let ghost (a, b, c, n, z, u, other) = (sign, bad, digits, value, nothing, unsaid, boxed); }
        let counted_ = chosen_if(digits, value, nothing);
        proof_decl! { let ghost inner = counted_; }
        let kept = chosen_if(bad, boxed, counted_);
        proof_decl! { let ghost middle = kept; }
        let r = chosen_if(sign, unsaid, kept);
        proof! {
            letters!["-" "0X"];
            assert forall|w: World, s: Scope, v: Value, v0: Value|
                #![trigger worth(w, *read, s, v), worth(w, other, s, v0)]
                worth(w, *read, s, v) && one_string(v) && worth(w, other, s, v0) && vendors(w.env) implies worth(w, r, s,
                    of_base(w.env, v, radix as int, little, v0)) by {
                let t = number::cast(v, Kind::Str, None, Fraction::Cut);
                assert(worth(w, same, s, v));
                assert(worth(w, spelled, s, t));
                assert(t is Str || t is Missing);
                assert(one_string(t));
                let x = (w.env.opened)(open_name("parse_int_range"@)).value;
                assert(worth(w, u, s, x));
                assert(worth(w, z, s, Value::Missing)) by {
                    lemma_constant_worth(w, Constant::Missing, bare_nothing, s);
                }
                let minus = text_is(t, means::Op::Prefix, "-"@);
                assert(true_when(w, a, s, minus));
                let other_prefix = if radix == 16 {
                    text_is(t, means::Op::Prefix, "0X"@)
                } else {
                    t matches Value::Str(of) && (starts(of, "0x"@) || starts(of, "0X"@) || starts(of, "16#"@))
                };
                assert(true_when(w, b, s, other_prefix));
                let unprefixed_ = match t {
                    Value::Str(of) => Value::Str(if radix == 16 { unprefixed_lower(of) } else { of }),
                    _ => Value::Missing,
                };
                assert(worth(w, bare_, s, unprefixed_));
                let d = match unprefixed_ {
                    Value::Str(of) => Value::Str(in_case(of, false)),
                    _ => Value::Missing,
                };
                assert(worth(w, lowered, s, d));
                let some_digits = d matches Value::Str(of) && of.len() > 0 && lowered_digits(of, radix as int);
                assert(true_when(w, c, s, some_digits));
                if let Value::Str(of) = d {
                    let bare_of = unprefixed_->Str_0;
                    assert(of.len() == bare_of.len());
                    lemma_lowered(bare_of, radix as int);
                    let written = if !some_digits {
                        Value::Missing
                    } else if little {
                        if of.len() % 2 == 1 {
                            x
                        } else {
                            counted(w.env, horner(swapped(of), 16))
                        }
                    } else {
                        counted(w.env, horner(of, radix as int))
                    };
                    if some_digits {
                        assert(worth(w, n, s, written));
                    }
                    assert(worth(w, inner, s, written));
                    assert(written == of_bare(w.env, bare_of, radix as int, little));
                    assert(worth(w, middle, s, if other_prefix { v0 } else { written }));
                    assert(worth(w, r, s, if minus { x } else if other_prefix { v0 } else { written }));
                    lemma_prefixes(t->Str_0);
                } else {
                    assert(worth(w, inner, s, Value::Missing));
                }
            }
        }
        r
    }
}

verus! {

/// Without `0x` or `16#` in front; `0X` is told apart before.
spec fn unprefixed_lower(s: Text) -> Text {
    if starts(s, "0x"@) {
        s.skip(2)
    } else if starts(s, "16#"@) {
        s.skip(3)
    } else {
        s
    }
}

/// All is trimmed where each character is.
proof fn lemma_all_of(s: Text, f: spec_fn(char) -> bool)
    ensures
        trimmed_start(s, f).len() == 0 <==> (forall|i: int|
            0 <= i < s.len() ==> f(#[trigger] s[i])),
    decreases s.len(),
{
    if s.len() > 0 && f(s[0]) {
        let later = s.skip(1);
        lemma_all_of(later, f);
        if forall|i: int| 0 <= i < later.len() ==> f(#[trigger] later[i]) {
            assert forall|i: int| 0 <= i < s.len() implies f(#[trigger] s[i]) by {
                if i > 0 {
                    assert(later[i - 1] == s[i]);
                }
            }
        }
        if forall|i: int| 0 <= i < s.len() ==> f(#[trigger] s[i]) {
            assert forall|i: int| 0 <= i < later.len() implies f(#[trigger] later[i]) by {
                assert(later[i] == s[i + 1]);
            }
        }
    }
}

} // verus!

verus! {

/// Sixteen, as the query leaves it out.
proof fn lemma_sixteen_written()
    ensures
        written_int(Some("16"@)) == Some(16int),
{
    reveal_strlit("16");
    let s = "16"@;
    assert(s =~= seq!['1', '6']);
    reveal_with_fuel(opentide_semantics::text::digits_value, 3);
    assert(s.drop_last() =~= seq!['1']);
    assert(s.drop_last().drop_last() =~= Seq::<char>::empty());
    assert(opentide_semantics::text::digits_value(s) == 16);
    assert forall|i: int| 0 <= i < s.len() implies super::digit_texts::is_digit(
        #[trigger] s[i],
    ) by {}
    lemma_read_digits(s);
}

/// What `parseInt()` gives is no list and no map, where the vendor gives none.
pub(in crate::cql) proof fn lemma_one_parsed(q: Asked, args: Seq<(Text, Arg)>)
    requires
        vendors(q.env),
    ensures
        parse_int_given(q, args) matches Some(v) ==> one_string(v),
{
    assert forall|name: Text|
        one_string(#[trigger] super::super::meaning::numbers::left_open(q, name)) by {}
    assert forall|s: Text|
        (#[trigger] opentide_semantics::text::read_number(s)) matches Some(v) ==> one_string(
            v,
        ) by {}
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// `parseInt()`: the field read as `radix` and `endian` say.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, boxed, s, v0) ==> worth(w, r, s,
                    match parse_int_given(q, args_of(*call)) { Some(v) => v, None => v0 }),
    )]
    pub(in crate::cql) fn parse_int(&self, call: &Call, cols: &Columns, boxed: Term) -> Term {
        proof! {
            letters!["field" "radix" "endian" "little" "big" "16"];
            lemma_argument(call.args@, "field"@);
            lemma_argument(call.args@, "radix"@);
            lemma_argument(call.args@, "endian"@);
            lemma_sixteen_written();
        }
        let radix: u8 = match place_of(call, "radix") {
            Written::LeftOut => 16,
            Written::Number(n) => {
                if !matches!(n, 2..=36) {
                    return boxed;
                }
                #[expect(
                    clippy::cast_possible_truncation,
                    clippy::cast_sign_loss,
                    reason = "from 2 to 36"
                )]
                let radix = n as u8;
                radix
            }
            Written::Other => return boxed,
        };
        let little = match given(call, "endian") {
            None => false,
            Some(endian) => match endian.literal() {
                Some(word) => {
                    if is_word(word.as_str(), "little") && radix == 16 {
                        true
                    } else if is_word(word.as_str(), "big") {
                        false
                    } else {
                        return boxed;
                    }
                }
                None => return boxed,
            },
        };
        proof_decl! {
            let ghost args = args_of(*call);
            let ghost base = radix as int;
        }
        proof! {
            assert(written_int(written_or(args, "radix"@, "16"@)) == Some(base));
            assert(written_or(args, "endian"@, "big"@) == Some(if little { "little"@ } else { "big"@ }));
            assert("little"@ != "big"@) by {
                assert("little"@.len() == 6 && "big"@.len() == 3);
            }
        }
        let (name, hedged) = match named(call, "field") {
            Named::Nothing => return boxed,
            Named::Field(name) => (name, false),
            Named::Default(name) => (name, true),
        };
        let written = match call.get("field") {
            Some(field) => field.at,
            None => call.at,
        };
        let read = self.read(&name, cols, written).0;
        proof_decl! { let ghost value = read; }
        let again = boxed.again();
        proof_decl! { let ghost (copy, other_box) = (again, boxed); }
        let made = if radix == 10 {
            self.parsed_ten(&read, again, call.at)
        } else {
            self.parsed_base(&read, radix, little, again, call.at)
        };
        proof_decl! { let ghost built = made; }
        let r = self.hedged(made, hedged, boxed, cols, call.at);
        proof! {
            assert(copy.formal() == other_box.formal());
            assert forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, other_box, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, other_box, s, v0) implies worth(w, r, s,
                    match parse_int_given(q, args) { Some(v) => v, None => v0 }) by {
                if !(hedged && other(q, "parameter_default"@)) {
                    lemma_seen(self.place(*cols), q, w, s);
                    lemma_field_seen(self.place(*cols), q, w, s, name@);
                    let v = field(q, name@);
                    assert(named_value(q, args, "field"@) == Some(v));
                    assert(worth(w, value, s, v));
                    assert(worth(w, copy, s, v0));
                    assert(vendors(w.env));
                    if radix == 10 {
                        assert(worth(w, built, s, of_ten(w.env, v, v0)));
                        lemma_of_ten(q, v, v0);
                    } else {
                        assert(worth(w, built, s, of_base(w.env, v, base, little, v0)));
                        lemma_of_base(q, v, base, little, v0);
                    }
                }
            }
        }
        r
    }
}

/// Whether a text is a word.
#[verus_spec(r => ensures r == (of@ == word@))]
fn is_word(of: &str, word: &str) -> bool {
    of == word
}
