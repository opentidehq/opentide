//! `subnet()`: the network of an IPv4 address, written as `192.168.10.0/23`.
//!
//! What is proved: the term is worth what `meaning`'s `subnet_given` says of the call, and
//! the call's box where that says nothing.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Arg;
use opentide_cql::reading::Call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::address::{dotted, read_address, read_network, short_number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, some_list, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{self, whole};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, in_network};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    decimal, digit, digits_value, find, joined, leading, split, starts,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Fraction};
#[cfg(verus_keep_ghost)]
use opentide_semantics::written::lemma_decimal;
use vstd::prelude::*;

use crate::called::concat;
#[cfg(verus_keep_ghost)]
use crate::called::{all_worth, comes_out, lemma_call_worth, lemma_calls, made_call, together};
use crate::cast::as_a;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each, says, says_function, says_term, terms_say};
use crate::placed::{present, term};
use crate::tested::{How, tested};
#[cfg(verus_keep_ghost)]
use crate::tested::{asking, lemma_made_so_tells, made_so};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, lemma_text_worth, there, true_when, worth};
use crate::words::{Kind, Truth};

#[cfg(verus_keep_ghost)]
use super::super::compared::lemma_one_passes;
#[cfg(verus_keep_ghost)]
use super::super::edits::parts::part_of;
use super::super::given::{Named, named};
#[cfg(verus_keep_ghost)]
use super::super::meaning::numbers::{
    masked, octet, subnet_given, subnet_of, subnet_text, two_to_the,
};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, args_of, field, other};
#[cfg(verus_keep_ghost)]
use super::super::seen::{lemma_field_seen, one_string};
use super::super::texts::chosen_if;
use super::super::values::leaves::{Written, place_of};
use super::super::{Columns, Lowerer};
#[cfg(verus_keep_ghost)]
use super::digit_texts::{lemma_read_digits, lemma_without_noughts};

/// The names of keys and functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- A dotted address
spec fn is_digit(c: char) -> bool {
    '0' <= c && c <= '9'
}

/// The digits at the start of a text are digits, and what follows them is none.
proof fn lemma_leads(s: Text)
    ensures
        leading(s) <= s.len(),
        forall|i: int| 0 <= i < leading(s) ==> is_digit(#[trigger] s[i]),
        leading(s) < s.len() ==> !is_digit(s[leading(s) as int]),
    decreases s.len(),
{
    if s.len() > 0 && is_digit(s[0]) {
        let later = s.skip(1);
        lemma_leads(later);
        assert forall|i: int| 0 <= i < leading(s) implies is_digit(#[trigger] s[i]) by {
            if i > 0 {
                assert(later[i - 1] == s[i]);
            }
        }
        if leading(s) < s.len() {
            assert(later[leading(later) as int] == s[leading(s) as int]);
        }
    }
}

/// Where a character stands for the first time.
proof fn lemma_place(s: Text, c: char, at: nat)
    requires
        at <= s.len(),
        forall|i: int| 0 <= i < at ==> #[trigger] s[i] != c,
        at < s.len() ==> s[at as int] == c,
    ensures
        opentide_semantics::address::place(s, c) == at,
    decreases s.len(),
{
    if s.len() > 0 && s[0] != c {
        let later = s.skip(1);
        assert(at > 0);
        assert forall|i: int| 0 <= i < at - 1 implies #[trigger] later[i] != c by {
            assert(later[i] == s[i + 1]);
        }
        lemma_place(later, c, (at - 1) as nat);
    }
}

/// Where the first point of a text is found.
proof fn lemma_find_point(s: Text, from: nat, at: nat)
    requires
        from <= at <= s.len(),
        forall|i: int| from <= i < at ==> #[trigger] s[i] != '.',
        at < s.len() ==> s[at as int] == '.',
    ensures
        find(s, "."@, from) == (if at < s.len() {
            Some(at)
        } else {
            None::<nat>
        }),
    decreases s.len() - from,
{
    reveal_strlit(".");
    assert("."@ =~= seq!['.']);
    let rest = s.skip(from as int);
    if from < s.len() {
        assert(rest.take(1) =~= seq![s[from as int]]);
        assert(seq![s[from as int]][0] == s[from as int]);
    }
    assert(starts(rest, "."@) <==> from < s.len() && s[from as int] == '.');
    if from < at {
        lemma_find_point(s, from + 1, at);
    } else if from == s.len() {
        assert(find(s, "."@, from + 1) is None);
    }
}

/// A number of a dotted address is written as its decimal digits are.
proof fn lemma_short(p: Text)
    requires
        p.len() > 0,
        p.len() == 1 || p[0] != '0',
        forall|i: int| 0 <= i < p.len() ==> is_digit(#[trigger] p[i]),
    ensures
        p == decimal(digits_value(p)),
{
    let n = digits_value(p);
    if p.len() == 1 {
        assert(p.drop_last() =~= Seq::<char>::empty());
        assert(digits_value(Seq::<char>::empty()) == 0);
        assert(is_digit(p[0]));
        assert(n == (p[0] as nat - 48) as nat);
        assert(digit(n as int) == p[0]);
        assert(p =~= decimal(n));
    } else {
        lemma_without_noughts(p);
        reveal_strlit("0");
        assert("0"@ =~= seq!['0']);
        assert(!"0"@.contains(p[0]));
        if n == 0 {
            assert(opentide_semantics::function::trimmed_start(p, |c: char| "0"@.contains(c)).len()
                == p.len());
        }
    }
}

/// An octet at the start of a dotted address, and what follows it.
#[verifier::spinoff_prover]
proof fn lemma_first_octet(s: Text, many: nat, before: nat) -> (r: (nat, Text))
    requires
        many >= 1,
        dotted(s, many, before) is Some,
    ensures
        r.0 <= 255,
        many == 1 ==> s == decimal(r.0) && dotted(s, many, before) == Some(before * 256 + r.0)
            && split(s, "."@) == seq![decimal(r.0)],
        many > 1 ==> s == decimal(r.0) + seq!['.'] + r.1 && dotted(
            r.1,
            (many - 1) as nat,
            before * 256 + r.0,
        ) == dotted(s, many, before) && split(s, "."@) == seq![decimal(r.0)] + split(r.1, "."@),
{
    reveal_strlit(".");
    let long = short_number(s, 3)->0;
    let p = s.take(long as int);
    let d = digits_value(p);
    lemma_leads(s);
    assert forall|i: int| 0 <= i < p.len() implies is_digit(#[trigger] p[i]) by {
        assert(p[i] == s[i]);
    }
    assert(p.len() == 1 || p[0] != '0');
    lemma_short(p);
    if many == 1 {
        assert(p =~= s);
        lemma_find_point(s, 0, s.len());
        (d, Seq::empty())
    } else {
        let rest = s.skip(long as int + 1);
        assert forall|i: int| 0 <= i < long implies #[trigger] s[i] != '.' by {
            assert(is_digit(s[i]));
        }
        lemma_find_point(s, 0, long);
        assert("."@.len() == 1);
        assert(s =~= p + seq!['.'] + rest);
        (d, rest)
    }
}

/// A text without the stroke of a network.
spec fn unstroked(s: Text) -> bool {
    forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] != '/'
}

/// Texts without it, put together.
proof fn lemma_unstroked(x: Text, y: Text)
    requires
        unstroked(x),
        unstroked(y),
    ensures
        unstroked(x + y),
{
    assert forall|i: int| 0 <= i < (x + y).len() implies #[trigger] (x + y)[i] != '/' by {
        if i < x.len() {
            assert((x + y)[i] == x[i]);
        } else {
            assert((x + y)[i] == y[i - x.len()]);
        }
    }
}

/// The digits of a number have none.
proof fn lemma_digits_unstroked(n: nat)
    ensures
        unstroked(decimal(n)),
{
    lemma_decimal(n);
    assert forall|i: int| 0 <= i < decimal(n).len() implies #[trigger] decimal(n)[i] != '/' by {
        assert('0' <= decimal(n)[i]);
    }
}

/// Four octets and their address.
proof fn lemma_octets_of(a: nat, b: nat, c: nat, d: nat)
    requires
        a <= 255,
        b <= 255,
        c <= 255,
        d <= 255,
    ensures
        ({
            let n = ((a * 256 + b) * 256 + c) * 256 + d;
            &&& n < 0x1_0000_0000
            &&& octet(n, 0) == a
            &&& octet(n, 1) == b
            &&& octet(n, 2) == c
            &&& octet(n, 3) == d
        }),
{
    let second = a * 256 + b;
    let third = second * 256 + c;
    let n = third * 256 + d;
    lemma_last_octet(third, d);
    lemma_last_octet(second, c);
    lemma_last_octet(a, b);
    assert(n / 65536 == n / 256 / 256);
    assert(n / 16777216 == n / 65536 / 256);
    assert(a % 256 == a);
}

/// A number with an octet after it.
proof fn lemma_last_octet(before: nat, last: nat)
    requires
        last <= 255,
    ensures
        (before * 256 + last) / 256 == before,
        (before * 256 + last) % 256 == last,
{
}

/// The four octets as they are written.
proof fn lemma_written_octets(a: nat, b: nat, c: nat, d: nat)
    ensures
        unstroked(
            decimal(a) + seq!['.'] + (decimal(b) + seq!['.'] + (decimal(c) + seq!['.'] + decimal(
                d,
            ))),
        ),
{
    let point = seq!['.'];
    assert(unstroked(point));
    lemma_digits_unstroked(a);
    lemma_digits_unstroked(b);
    lemma_digits_unstroked(c);
    lemma_digits_unstroked(d);
    lemma_unstroked(decimal(c), point);
    lemma_unstroked(decimal(c) + point, decimal(d));
    let third = decimal(c) + point + decimal(d);
    lemma_unstroked(decimal(b), point);
    lemma_unstroked(decimal(b) + point, third);
    let second = decimal(b) + point + third;
    lemma_unstroked(decimal(a), point);
    lemma_unstroked(decimal(a) + point, second);
}

/// An IPv4 address is its four octets with points between them.
proof fn lemma_four_octets(s: Text)
    requires
        dotted(s, 4, 0) is Some,
    ensures
        ({
            let n = dotted(s, 4, 0)->0;
            &&& n < 0x1_0000_0000
            &&& split(s, "."@) == seq![
                decimal(octet(n, 0)),
                decimal(octet(n, 1)),
                decimal(octet(n, 2)),
                decimal(octet(n, 3)),
            ]
            &&& unstroked(s)
        }),
{
    hide(dotted);
    hide(split);
    hide(decimal);
    let (a, r1) = lemma_first_octet(s, 4, 0);
    let (b, r2) = lemma_first_octet(r1, 3, a);
    let (c, r3) = lemma_first_octet(r2, 2, a * 256 + b);
    let (d, _none) = lemma_first_octet(r3, 1, (a * 256 + b) * 256 + c);
    let n = ((a * 256 + b) * 256 + c) * 256 + d;
    assert(dotted(s, 4, 0) == Some(n));
    lemma_octets_of(a, b, c, d);
    assert(split(s, "."@) =~= seq![decimal(a), decimal(b), decimal(c), decimal(d)]);
    assert(s == decimal(a) + seq!['.'] + r1);
    assert(r1 == decimal(b) + seq!['.'] + r2);
    assert(r2 == decimal(c) + seq!['.'] + r3);
    assert(r3 == decimal(d));
    lemma_written_octets(a, b, c, d);
}

// ---- Which texts are an IPv4 address
/// An address of noughts, one number at a time.
proof fn lemma_nought(rest: Text, many: nat)
    ensures
        many > 1 ==> dotted(seq!['0', '.'] + rest, many, 0) == dotted(rest, (many - 1) as nat, 0),
        dotted(seq!['0'], 1, 0) == Some(0nat),
{
    let one_nought = seq!['0'];
    assert(one_nought.drop_last() =~= Seq::<char>::empty());
    assert(digits_value(Seq::<char>::empty()) == 0);
    assert(digits_value(one_nought) == 0);
    assert(one_nought.skip(1) =~= Seq::<char>::empty());
    assert(leading(Seq::<char>::empty()) == 0);
    assert(leading(one_nought) == 1);
    assert(one_nought.take(1) =~= one_nought);
    if many > 1 {
        let s = seq!['0', '.'] + rest;
        lemma_leads(s);
        lemma_leads(s.skip(1));
        assert(s.skip(1)[0] == '.');
        assert(leading(s.skip(1)) == 0);
        assert(leading(s) == 1);
        assert(s.take(1) =~= one_nought);
        assert(s[1] == '.');
        assert(s.skip(2) =~= rest);
    }
}

/// The network that all IPv4 addresses are in.
proof fn lemma_all_addresses()
    ensures
        read_network("0.0.0.0/0"@) == Some((false, 0nat, Some(0nat))),
{
    reveal_strlit("0.0.0.0/0");
    let text = "0.0.0.0/0"@;
    assert(text =~= seq!['0', '.', '0', '.', '0', '.', '0', '/', '0']);
    assert forall|i: int| 0 <= i < 7 implies #[trigger] text[i] != '/' by {}
    lemma_place(text, '/', 7);
    let address = text.take(7);
    let one_nought = seq!['0'];
    let two = seq!['0', '.'] + one_nought;
    let three = seq!['0', '.'] + two;
    assert(address =~= seq!['0', '.'] + three);
    lemma_nought(three, 4);
    lemma_nought(two, 3);
    lemma_nought(one_nought, 2);
    assert(dotted(address, 4, 0) == Some(0nat));
    let prefix = text.skip(8);
    assert(prefix =~= one_nought);
    assert(one_nought.drop_last() =~= Seq::<char>::empty());
    assert(digits_value(Seq::<char>::empty()) == 0);
    assert(one_nought.skip(1) =~= Seq::<char>::empty());
    assert(leading(Seq::<char>::empty()) == 0);
}

/// A text is in the network of all IPv4 addresses exactly where it is one.
proof fn lemma_is_address(s: Text)
    ensures
        in_network(Value::Str(s), Value::Str("0.0.0.0/0"@)) is True <==> (read_address(
            s,
        ) matches Some((false, _))),
{
    lemma_all_addresses();
    assert(two_to(32) == 0x1_0000_0000) by {
        reveal_with_fuel(two_to, 33);
    }
    if let Some((false, n)) = read_address(s) {
        assert(dotted(s, 4, 0) == Some(n));
        lemma_four_octets(s);
        lemma_place(s, '/', s.len());
        assert(read_network(s) == Some((false, n, None::<nat>)));
        assert(n / 0x1_0000_0000 == 0);
    }
}

/// A test of that network is true exactly where `in_network` is.
proof fn lemma_network_test(e: Env, own: Map<Text, Text>, case: Case, v: Value, x: Text)
    requires
        one_string(v),
    ensures
        (compare(e, own, asking(means::Op::Cidr, case, None), v, Value::Str(x)) is True) == (
        in_network(v, Value::Str(x)) is True),
{
    hide(in_network);
    assert(one(v) == v);
    assert(v is Missing ==> !(in_network(v, Value::Str(x)) is True)) by {
        reveal(in_network);
    }
}

// ---- The parts of the network
/// How many bits of the octet of this number a prefix keeps.
spec fn kept(bits: int, i: int) -> int {
    if bits - 8 * i <= 0 {
        0
    } else if bits - 8 * i >= 8 {
        8
    } else {
        bits - 8 * i
    }
}

/// What the module has for an octet: a number where some of its bits are cleared.
spec fn part(n: nat, bits: int, i: int) -> Value {
    if 0 < kept(bits, i) < 8 {
        Value::Int(masked(n, bits, i) as int)
    } else {
        Value::Str(decimal(masked(n, bits, i)))
    }
}

/// The mask of an octet of which so many bits are kept.
spec fn mask_of(kept: int) -> int {
    if kept == 1 {
        128
    } else if kept == 2 {
        192
    } else if kept == 3 {
        224
    } else if kept == 4 {
        240
    } else if kept == 5 {
        248
    } else if kept == 6 {
        252
    } else {
        254
    }
}

/// The mask clears the bits below the unit.
proof fn lemma_mask(o: i64, kept: int)
    requires
        0 <= o < 256,
        0 < kept < 8,
    ensures
        (o & (mask_of(kept) as i64)) as int == (o as int / two_to_the((8 - kept) as nat) as int)
            * two_to_the((8 - kept) as nat),
{
    reveal_with_fuel(two_to_the, 9);
    let u = o as u64;
    assert(u < 256);
    assert((o & 128i64) == ((o as u64) & 128u64) as i64) by (bit_vector)
        requires
            0 <= o < 256,
    ;
    assert((o & 192i64) == ((o as u64) & 192u64) as i64) by (bit_vector)
        requires
            0 <= o < 256,
    ;
    assert((o & 224i64) == ((o as u64) & 224u64) as i64) by (bit_vector)
        requires
            0 <= o < 256,
    ;
    assert((o & 240i64) == ((o as u64) & 240u64) as i64) by (bit_vector)
        requires
            0 <= o < 256,
    ;
    assert((o & 248i64) == ((o as u64) & 248u64) as i64) by (bit_vector)
        requires
            0 <= o < 256,
    ;
    assert((o & 252i64) == ((o as u64) & 252u64) as i64) by (bit_vector)
        requires
            0 <= o < 256,
    ;
    assert((o & 254i64) == ((o as u64) & 254u64) as i64) by (bit_vector)
        requires
            0 <= o < 256,
    ;
    assert((u & 128u64) == (u / 128u64) * 128u64) by (bit_vector)
        requires
            u < 256,
    ;
    assert((u & 192u64) == (u / 64u64) * 64u64) by (bit_vector)
        requires
            u < 256,
    ;
    assert((u & 224u64) == (u / 32u64) * 32u64) by (bit_vector)
        requires
            u < 256,
    ;
    assert((u & 240u64) == (u / 16u64) * 16u64) by (bit_vector)
        requires
            u < 256,
    ;
    assert((u & 248u64) == (u / 8u64) * 8u64) by (bit_vector)
        requires
            u < 256,
    ;
    assert((u & 252u64) == (u / 4u64) * 4u64) by (bit_vector)
        requires
            u < 256,
    ;
    assert((u & 254u64) == (u / 2u64) * 2u64) by (bit_vector)
        requires
            u < 256,
    ;
}

/// The kept bits of an octet, where they are some of them, all or none.
proof fn lemma_masked(n: nat, bits: int, i: int)
    requires
        0 <= i < 4,
    ensures
        kept(bits, i) == 0 ==> masked(n, bits, i) == 0,
        kept(bits, i) == 8 ==> masked(n, bits, i) == octet(n, i),
        0 < kept(bits, i) < 8 ==> masked(n, bits, i) == (octet(n, i) / two_to_the(
            (8 - kept(bits, i)) as nat,
        )) * two_to_the((8 - kept(bits, i)) as nat),
        octet(n, i) < 256,
{
    reveal_with_fuel(two_to_the, 9);
    let o = octet(n, i);
    assert(o < 256);
    assert(two_to_the(8) == 256 && two_to_the(0) == 1);
    assert((o / 256) * 256 == 0 && (o / 1) * 1 == o);
}

// ---- Calls
/// `bit_and` as a call is read as that function.
proof fn lemma_made_bit_and(r: Term, args: Seq<Term>)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(args),
                xs,
            ) && says_function(call_json("bit_and"@, each(args)), f)),
    ensures
        made_call(r, means::Function::BitAnd, args),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part" "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size" "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and" "bit_or" "bit_xor" "call" "args" "lists" "missing"];
    lemma_calls("bit_and"@, each(args));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == means::Function::BitAnd && terms_say(
        each(args),
        xs,
    )) by {
        reveal(says_function);
        reveal(form::function_form);
    }
}

/// The number an octet's digits are cast to.
proof fn lemma_octet_number(o: nat)
    requires
        o < 256,
    ensures
        number::cast(
            Value::Str(decimal(o)),
            opentide_semantics::words::Kind::Int,
            None,
            Fraction::Cut,
        ) == Value::Int(o as int),
{
    lemma_decimal(o);
    let digits = decimal(o);
    assert forall|i: int| 0 <= i < digits.len() implies super::digit_texts::is_digit(
        #[trigger] digits[i],
    ) by {}
    lemma_read_digits(digits);
}

/// `bit_and` of an octet's number and its mask.
proof fn lemma_and_out(e: Env, o: int, mask: int, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        0 <= o < 256,
        0 <= mask < 256,
    ensures
        call(e, means::Function::BitAnd, seq![Value::Int(o), Value::Int(mask)], false, inner)
            == Ok::<Value, Stop>(Value::Int(((o as i64) & (mask as i64)) as int)),
{
    let args = seq![Value::Int(o), Value::Int(mask)];
    let own = args.map_values(|v: Value| one(v));
    assert(own =~= args);
    reveal(call);
    assert(!some_missing(own));
    assert(!some_list(own, 0));
    reveal(function);
    assert(whole(own[0]) == Some(o));
    assert(whole(own[1]) == Some(mask));
}

/// One text more at the end of those that are put together.
proof fn lemma_one_more(values: Seq<Value>, v: Value, done: Text, more: Text)
    requires
        together(values, Seq::empty()) == Value::Str(done),
        values.len() > 0,
        as_text(v) == Some(more),
    ensures
        together(values.push(v), Seq::empty()) == Value::Str(done + more),
{
    let all = values.push(v);
    assert(all.drop_last() =~= values);
    let parts = opentide_semantics::function::all_texts(values)->0;
    lemma_as_many(values);
    assert(parts.push(more).drop_last() =~= parts);
    assert(joined(parts.push(more), Seq::empty()) =~= joined(parts, Seq::empty()) + more);
}

/// There is a text for each value.
proof fn lemma_as_many(values: Seq<Value>)
    requires
        opentide_semantics::function::all_texts(values) is Some,
    ensures
        opentide_semantics::function::all_texts(values)->0.len() == values.len(),
    decreases values.len(),
{
    if values.len() > 0 {
        lemma_as_many(values.drop_last());
    }
}

/// The parts of a network, put together, are its text.
proof fn lemma_network_text(n: nat, bits: int)
    requires
        0 <= bits <= 32,
    ensures
        ({
            let dot = Value::Str("."@);
            together(
                seq![
                    part(n, bits, 0),
                    dot,
                    part(n, bits, 1),
                    dot,
                    part(n, bits, 2),
                    dot,
                    part(n, bits, 3),
                    Value::Str("/"@),
                    Value::Int(bits),
                ],
                Seq::empty(),
            ) == Value::Str(subnet_text(n, bits))
        }),
{
    reveal_strlit(".");
    reveal_strlit("/");
    assert("."@ =~= seq!['.']);
    assert("/"@ =~= seq!['/']);
    let dot = Value::Str("."@);
    let slash = Value::Str("/"@);
    let d = |i: int| decimal(masked(n, bits, i));
    assert forall|i: int| 0 <= i < 4 implies as_text(#[trigger] part(n, bits, i)) == Some(d(i)) by {
        lemma_masked(n, bits, i);
    }
    let v1 = seq![part(n, bits, 0)];
    assert(v1.drop_last() =~= Seq::<Value>::empty());
    assert(opentide_semantics::function::all_texts(Seq::<Value>::empty()) == Some(
        Seq::<Text>::empty(),
    ));
    assert(as_text(part(n, bits, 0)) == Some(d(0)));
    assert(opentide_semantics::function::all_texts(v1) == Some(Seq::<Text>::empty().push(d(0))));
    assert(joined(Seq::<Text>::empty().push(d(0)), Seq::empty()) == d(0));
    assert(together(v1, Seq::empty()) == Value::Str(d(0)));
    let t2 = d(0) + "."@;
    let v2 = v1.push(dot);
    lemma_one_more(v1, dot, d(0), "."@);
    let v3 = v2.push(part(n, bits, 1));
    lemma_one_more(v2, part(n, bits, 1), t2, d(1));
    let v4 = v3.push(dot);
    lemma_one_more(v3, dot, t2 + d(1), "."@);
    let v5 = v4.push(part(n, bits, 2));
    lemma_one_more(v4, part(n, bits, 2), t2 + d(1) + "."@, d(2));
    let v6 = v5.push(dot);
    lemma_one_more(v5, dot, t2 + d(1) + "."@ + d(2), "."@);
    let v7 = v6.push(part(n, bits, 3));
    lemma_one_more(v6, part(n, bits, 3), t2 + d(1) + "."@ + d(2) + "."@, d(3));
    let v8 = v7.push(slash);
    lemma_one_more(v7, slash, t2 + d(1) + "."@ + d(2) + "."@ + d(3), "/"@);
    let v9 = v8.push(Value::Int(bits));
    assert(as_text(Value::Int(bits)) == Some(decimal(bits as nat)));
    lemma_one_more(
        v8,
        Value::Int(bits),
        t2 + d(1) + "."@ + d(2) + "."@ + d(3) + "/"@,
        decimal(bits as nat),
    );
    assert(v9 =~= seq![
        part(n, bits, 0),
        dot,
        part(n, bits, 1),
        dot,
        part(n, bits, 2),
        dot,
        part(n, bits, 3),
        slash,
        Value::Int(bits),
    ]);
    assert(t2 + d(1) + "."@ + d(2) + "."@ + d(3) + "/"@ + decimal(bits as nat) =~= subnet_text(
        n,
        bits,
    ));
}

// ---- What the functions below speak of
/// The number of the IPv4 address that a value writes.
#[verifier::opaque]
spec fn address_of(v: Value) -> Option<nat> {
    match as_text(v) {
        Some(t) => dotted(t, 4, 0),
        None => None,
    }
}

/// The network of that address, as a module has it.
#[verifier::opaque]
spec fn written_network(v: Value, bits: int) -> Value {
    Value::Str(subnet_text(address_of(v)->0, bits))
}

/// What the module has for the octet with this number.
spec fn part_at_of(v: Value, bits: int, i: int) -> Value {
    part(address_of(v)->0, bits, i)
}

/// The part of an address that stands for an octet is that octet.
proof fn lemma_octet_of(v: Value, i: int)
    requires
        address_of(v) is Some,
        0 <= i < 4,
    ensures
        part_of(v, "."@, i) == Value::Str(decimal(octet(address_of(v)->0, i))),
        octet(address_of(v)->0, i) < 256,
{
    reveal(address_of);
    let t = as_text(v)->0;
    lemma_four_octets(t);
}

/// What the meaning says of a value's network.
proof fn lemma_subnet_of(v: Value, bits: int)
    requires
        v is Str || as_text(v) is Some || as_text(v) is None,
    ensures
        as_text(v) is None ==> subnet_of(v, bits) == Some(Value::Missing),
        as_text(v) is Some && address_of(v) is Some ==> subnet_of(v, bits) == Some(
            written_network(v, bits),
        ),
        as_text(v) is Some && address_of(v) is None ==> subnet_of(v, bits) is None,
{
    reveal(address_of);
    reveal(written_network);
    if let Some(t) = as_text(v) {
        match dotted(t, 4, 0) {
            Some(n) => {
                assert(read_address(t) == Some((false, n)));
            },
            None => {
                assert(!(read_address(t) matches Some((false, _))));
            },
        }
    }
}

/// The text of a value is an IPv4 address exactly where the value has one.
proof fn lemma_address_of(v: Value, t: Text)
    requires
        as_text(v) == Some(t),
    ensures
        address_of(v) is Some <==> (read_address(t) matches Some((false, _))),
{
    reveal(address_of);
    match dotted(t, 4, 0) {
        Some(n) => {
            assert(read_address(t) == Some((false, n)));
        },
        None => {
            assert(!(read_address(t) matches Some((false, _))));
        },
    }
}

/// The parts, put together, are the network.
proof fn lemma_network_parts(v: Value, bits: int)
    requires
        0 <= bits <= 32,
    ensures
        ({
            let dot = Value::Str("."@);
            together(
                seq![
                    part_at_of(v, bits, 0),
                    dot,
                    part_at_of(v, bits, 1),
                    dot,
                    part_at_of(v, bits, 2),
                    dot,
                    part_at_of(v, bits, 3),
                    Value::Str("/"@),
                    Value::Int(bits),
                ],
                Seq::empty(),
            ) == written_network(v, bits)
        }),
{
    reveal(written_network);
    lemma_network_text(address_of(v)->0, bits);
}

/// The text a value is cast to is its text.
proof fn lemma_text_of(v: Value)
    requires
        one_string(v),
    ensures
        number::cast(v, opentide_semantics::words::Kind::Str, None, Fraction::Cut) == (
        match as_text(v) {
            Some(t) => Value::Str(t),
            None => Value::Missing,
        }),
{
    assert(one(v) == v);
}

/// And it has the same address.
proof fn lemma_same_address(v: Value, t: Value)
    requires
        t == (match as_text(v) {
            Some(x) => Value::Str(x),
            None => Value::Missing,
        }),
    ensures
        address_of(t) == address_of(v),
{
    reveal(address_of);
}

/// The octets of an address that keep nothing.
proof fn lemma_nought_part(n: nat, bits: int, i: int)
    requires
        0 <= i < 4,
        kept(bits, i) == 0,
    ensures
        part(n, bits, i) == Value::Str("0"@),
{
    reveal_strlit("0");
    lemma_masked(n, bits, i);
    assert(digit(0) == '0');
    assert(decimal(0) =~= "0"@);
}

/// A test of the network of all IPv4 addresses, as it is written.
proof fn lemma_tested_network(
    w: World,
    asked: Predicate,
    same: Term,
    given: Seq<Term>,
    how: How,
    s: Scope,
    v: Value,
)
    requires
        v is Str || v is Missing,
        worth(w, same, s, v),
        given.len() == 1,
        worth(w, given[0], s, Value::Str("0.0.0.0/0"@)),
        !how.all,
        how.every is None,
        how.converted is None,
        !how.negated,
        how.missing == Truth::False,
        forall|p: means::Predicate| #[trigger]
            says(asked.formal(), p) ==> made_so(p, same, Op::Cidr, given, how),
    ensures
        true_when(w, asked, s, v is Str && address_of(v) is Some),
{
    let holds = v is Str && address_of(v) is Some;
    let told = seq![Value::Str("0.0.0.0/0"@)];
    assert forall|i: int| 0 <= i < given.len() implies worth(
        w,
        #[trigger] given[i],
        s,
        told[i],
    ) by {}
    assert forall|p: means::Predicate| #[trigger]
        says(asked.formal(), p) implies crate::told::tells(w, p, s, holds) by {
        let t = p->Test_0;
        let case = opentide_semantics::env::taken(w.env, t.case);
        lemma_made_so_tells(w, p, same, Op::Cidr, given, how, s, v, told);
        lemma_one_passes(w.env, w.module.tokenizers, t.op, case, how, v, told[0]);
        assert(told =~= seq![told[0]]);
        lemma_network_test(w.env, w.module.tokenizers, case, v, "0.0.0.0/0"@);
        if let Value::Str(of) = v {
            lemma_is_address(of);
            lemma_address_of(v, of);
        } else {
            lemma_no_network(v, Value::Str("0.0.0.0/0"@));
        }
    }
}

/// Nothing is in no network.
proof fn lemma_no_network(v: Value, x: Value)
    requires
        v is Missing,
    ensures
        !(in_network(v, x) is True),
{
}

/// A network is one string.
pub(in crate::cql) proof fn lemma_one_subnet(q: Asked, args: Seq<(Text, Arg)>)
    ensures
        subnet_given(q, args) matches Some(v) ==> one_string(v),
{
}

/// Whether a value is the text of an address.
spec fn known_address(v: Value) -> bool {
    as_text(v) is Some && address_of(v) is Some
}

/// The choice the term makes, of values alone, is what the meaning says.
proof fn lemma_subnet_chosen(v: Value, bits: int, v0: Value)
    requires
        one_string(v),
    ensures
        ({
            let rest = if as_text(v) is Some {
                v0
            } else {
                Value::Missing
            };
            (if known_address(v) {
                written_network(v, bits)
            } else {
                rest
            }) == (match subnet_of(v, bits) {
                Some(x) => x,
                None => v0,
            })
        }),
{
    lemma_subnet_of(v, bits);
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// An octet with the bits that the prefix does not keep cleared.
    #[verus_spec(r =>
        requires
            0 < kept_bits < 8,
        ensures
            forall|w: World, s: Scope, o: nat| #![trigger worth(w, taken, s, Value::Str(decimal(o)))]
                worth(w, taken, s, Value::Str(decimal(o))) && o < 256 ==> worth(w, r, s,
                    Value::Int(((o as int / two_to_the((8 - kept_bits) as nat) as int) * two_to_the((8 - kept_bits) as nat)) as int)),
    )]
    fn cleared_octet(&self, taken: Term, kept_bits: u8, at: ByteSpan) -> Term {
        let mask: i64 = if kept_bits == 1 {
            128
        } else if kept_bits == 2 {
            192
        } else if kept_bits == 3 {
            224
        } else if kept_bits == 4 {
            240
        } else if kept_bits == 5 {
            248
        } else if kept_bits == 6 {
            252
        } else {
            254
        };
        proof_decl! { let ghost picked = taken; }
        let number = as_a(taken, Kind::Int, None);
        let cleared = self.whole(mask, at);
        proof_decl! { let ghost (a, b) = (number, cleared); }
        proof_decl! { let ghost args = seq![a, b]; }
        let made = self.two("bit_and", number, cleared, at);
        proof! {
            lemma_made_bit_and(made, args);
            assert forall|w: World, s: Scope, o: nat| #![trigger worth(w, picked, s, Value::Str(decimal(o)))]
                worth(w, picked, s, Value::Str(decimal(o))) && o < 256 implies worth(w, made, s,
                    Value::Int(((o as int / two_to_the((8 - kept_bits) as nat) as int) * two_to_the((8 - kept_bits) as nat)) as int)) by {
                lemma_octet_number(o);
                assert(worth(w, a, s, Value::Int(o as int)));
                assert(worth(w, b, s, Value::Int(mask as int)));
                lemma_mask(o as i64, kept_bits as int);
                let values = seq![Value::Int(o as int), Value::Int(mask as int)];
                let out = Value::Int(((o as i64) & mask) as int);
                assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger] call(w.env, means::Function::BitAnd, values, false, inner) == Ok::<Value, Stop>(out) by {
                    lemma_and_out(w.env, o as int, mask as int, inner);
                }
                assert(comes_out(w.env, means::Function::BitAnd, values, out));
                assert forall|k: int| 0 <= k < args.len() implies worth(w, #[trigger] args[k], s, values[k]) by {}
                lemma_call_worth(w, made, means::Function::BitAnd, args, s, values, out);
            }
        }
        made
    }

    /// The part of the network's text for one octet, with the bits that the prefix does not
    /// keep cleared.
    #[verus_spec(r =>
        requires
            i < 4,
            bits <= 32,
        ensures
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, *read, s, v)]
                worth(w, *read, s, v) && one_string(v) && address_of(v) is Some ==> worth(w, r, s, part_at_of(v, bits as int, i as int)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn network_part(&self, read: &Term, bits: u8, i: u8, at: ByteSpan) -> Term {
        let before = 8 * i;
        let kept_bits: u8 = if bits <= before {
            0
        } else if bits - before >= 8 {
            8
        } else {
            bits - before
        };
        proof! { assert(kept_bits as int == kept(bits as int, i as int)); }
        if kept_bits == 0 {
            let nought = Term::text("0");
            proof_decl! { let ghost bare_nought = nought; }
            let r = term(&self.s, nought, at);
            proof! {
                reveal_strlit("0");
                assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, *read, s, v)]
                    worth(w, *read, s, v) && one_string(v) && address_of(v) is Some implies worth(w, r, s, part_at_of(v, bits as int, i as int)) by {
                    lemma_nought_part(address_of(v)->0, bits as int, i as int);
                    lemma_text_worth(w, bare_nought, s, "0"@);
                }
            }
            return r;
        }
        let taken = self.one_part(read, ".", i64::from(i), at);
        proof_decl! { let ghost picked = taken; }
        if kept_bits == 8 {
            proof! {
                assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, *read, s, v)]
                    worth(w, *read, s, v) && one_string(v) && address_of(v) is Some implies worth(w, picked, s, part_at_of(v, bits as int, i as int)) by {
                    lemma_octet_of(v, i as int);
                    lemma_masked(address_of(v)->0, bits as int, i as int);
                }
            }
            return taken;
        }
        let made = self.cleared_octet(taken, kept_bits, at);
        proof! {
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, *read, s, v)]
                worth(w, *read, s, v) && one_string(v) && address_of(v) is Some implies worth(w, made, s, part_at_of(v, bits as int, i as int)) by {
                lemma_octet_of(v, i as int);
                lemma_masked(address_of(v)->0, bits as int, i as int);
                let o = octet(address_of(v)->0, i as int);
                assert(worth(w, picked, s, Value::Str(decimal(o))));
            }
        }
        made
    }

    /// A text of the query's, at its place.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Str(of@)),
    )]
    fn written_at(&self, of: &str, at: ByteSpan) -> Term {
        let made = Term::text(of);
        proof_decl! { let ghost bare = made; }
        let r = term(&self.s, made, at);
        proof! {
            assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Str(of@)) by {
                lemma_text_worth(w, bare, s, of@);
            }
        }
        r
    }

    /// The network of an address that is one of IPv4.
    #[verus_spec(r =>
        requires
            bits <= 32,
        ensures
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, *read, s, v)]
                worth(w, *read, s, v) && one_string(v) && address_of(v) is Some ==> worth(w, r, s, written_network(v, bits as int)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn network_of(&self, read: &Term, bits: u8, at: ByteSpan) -> Term {
        let first = self.network_part(read, bits, 0, at);
        let second = self.network_part(read, bits, 1, at);
        let third = self.network_part(read, bits, 2, at);
        let fourth = self.network_part(read, bits, 3, at);
        let dots = (
            self.written_at(".", at),
            self.written_at(".", at),
            self.written_at(".", at),
        );
        let slash = self.written_at("/", at);
        let length = self.whole(i64::from(bits), at);
        let parts = vec![
            first, dots.0, second, dots.1, third, dots.2, fourth, slash, length,
        ];
        proof_decl! { let ghost given = parts@; }
        let made = concat(parts);
        proof_decl! { let ghost put = made; }
        let r = term(&self.s, made, at);
        proof! {
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, *read, s, v)]
                worth(w, *read, s, v) && one_string(v) && address_of(v) is Some implies worth(w, r, s, written_network(v, bits as int)) by {
                let dot = Value::Str("."@);
                let values = seq![part_at_of(v, bits as int, 0), dot, part_at_of(v, bits as int, 1), dot, part_at_of(v, bits as int, 2), dot, part_at_of(v, bits as int, 3), Value::Str("/"@), Value::Int(bits as int)];
                assert forall|k: int| 0 <= k < given.len() implies worth(w, #[trigger] given[k], s, values[k]) by {
                    if k == 0 || k == 2 || k == 4 || k == 6 {
                    } else if k == 8 {
                    }
                }
                assert(all_worth(w, given, s, values));
                lemma_network_parts(v, bits as int);
                assert(worth(w, put, s, written_network(v, bits as int)));
            }
        }
        r
    }

    /// Whether a value is an IPv4 address.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, *text, s, v)]
                worth(w, *text, s, v) && (v is Str || v is Missing) ==> true_when(w, r, s,
                    v is Str && address_of(v) is Some),
    )]
    fn is_address(&self, text: &Term, at: ByteSpan) -> Predicate {
        let copy = text.again();
        proof_decl! { let ghost same = copy; }
        let all = Term::text("0.0.0.0/0");
        proof_decl! { let ghost network = all; }
        let values = vec![all];
        proof_decl! { let ghost given = values@; }
        let how = How {
            all: false,
            every: None,
            converted: None,
            negated: false,
            missing: Truth::False,
        };
        let within = tested(copy, Op::Cidr, values, how);
        proof_decl! { let ghost asked = within; }
        let r = crate::placed::put(&self.s, within, at);
        proof! {
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, *text, s, v)]
                worth(w, *text, s, v) && (v is Str || v is Missing) implies true_when(w, r, s,
                    v is Str && address_of(v) is Some) by {
                lemma_text_worth(w, network, s, "0.0.0.0/0"@);
                assert(worth(w, same, s, v));
                lemma_tested_network(w, asked, same, given, how, s, v);
            }
        }
        r
    }

    /// The box of a text that is no address, and nothing of no text.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value, v0: Value|
                #![trigger worth(w, text, s, v), worth(w, boxed, s, v0)]
                worth(w, text, s, v) && (v is Str || v is Missing) && worth(w, boxed, s, v0) ==> worth(w, r, s,
                    if v is Str { v0 } else { Value::Missing }),
    )]
    fn unread_address(&self, text: Term, boxed: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost same = text; }
        let there_is = present(&self.s, text, at);
        let nothing = Term::constant(Constant::Missing);
        proof_decl! { let ghost bare_nothing = nothing; }
        let nothing = term(&self.s, nothing, at);
        proof_decl! { let ghost (c, z, other) = (there_is, nothing, boxed); }
        let r = chosen_if(there_is, boxed, nothing);
        proof! {
            assert forall|w: World, s: Scope, v: Value, v0: Value|
                #![trigger worth(w, same, s, v), worth(w, other, s, v0)]
                worth(w, same, s, v) && (v is Str || v is Missing) && worth(w, other, s, v0) implies worth(w, r, s,
                    if v is Str { v0 } else { Value::Missing }) by {
                assert(worth(w, z, s, Value::Missing)) by {
                    lemma_constant_worth(w, Constant::Missing, bare_nothing, s);
                }
                assert(true_when(w, c, s, there(v)));
            }
        }
        r
    }

    /// The text of a value, whether it is an address, and its network where it is.
    #[verus_spec(r =>
        requires
            bits <= 32,
        ensures
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, *read, s, v)]
                worth(w, *read, s, v) && one_string(v) ==> {
                    &&& worth(w, r.0, s, match as_text(v) { Some(t) => Value::Str(t), None => Value::Missing })
                    &&& true_when(w, r.1, s, known_address(v))
                    &&& known_address(v) ==> worth(w, r.2, s, written_network(v, bits as int))
                },
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn address_network(&self, read: &Term, bits: u8, at: ByteSpan) -> (Term, Predicate, Term) {
        let copy = read.again();
        proof_decl! { let ghost same = copy; }
        let text = as_a(copy, Kind::Str, None);
        proof_decl! { let ghost spelled = text; }
        let known = self.is_address(&text, at);
        let network = self.network_of(read, bits, at);
        proof! {
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, *read, s, v)]
                worth(w, *read, s, v) && one_string(v) implies {
                    &&& worth(w, spelled, s, match as_text(v) { Some(t) => Value::Str(t), None => Value::Missing })
                    &&& true_when(w, known, s, known_address(v))
                    &&& known_address(v) ==> worth(w, network, s, written_network(v, bits as int))
                } by {
                let t = number::cast(v, Kind::Str, None, Fraction::Cut);
                lemma_text_of(v);
                lemma_same_address(v, t);
                assert(worth(w, same, s, v));
                assert(worth(w, spelled, s, t));
                assert(t is Str || t is Missing);
                assert(true_when(w, known, s, t is Str && address_of(t) is Some));
            }
        }
        (text, known, network)
    }

    /// The network of a value: its box for a text that is no IPv4 address, nothing for
    /// none.
    #[verus_spec(r =>
        requires
            bits <= 32,
        ensures
            forall|w: World, s: Scope, v: Value, v0: Value|
                #![trigger worth(w, *read, s, v), worth(w, boxed, s, v0)]
                worth(w, *read, s, v) && one_string(v) && worth(w, boxed, s, v0) ==> worth(w, r, s,
                    match subnet_of(v, bits as int) { Some(x) => x, None => v0 }),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn subnet_term(&self, read: &Term, bits: u8, boxed: Term, at: ByteSpan) -> Term {
        let (text, known, network) = self.address_network(read, bits, at);
        proof_decl! { let ghost (spelled, a, b, other) = (text, known, network, boxed); }
        let unread = self.unread_address(text, boxed, at);
        proof_decl! { let ghost rest = unread; }
        let r = chosen_if(known, network, unread);
        proof! {
            assert forall|w: World, s: Scope, v: Value, v0: Value|
                #![trigger worth(w, *read, s, v), worth(w, other, s, v0)]
                worth(w, *read, s, v) && one_string(v) && worth(w, other, s, v0) implies worth(w, r, s,
                    match subnet_of(v, bits as int) { Some(x) => x, None => v0 }) by {
                let t = match as_text(v) { Some(x) => Value::Str(x), None => Value::Missing };
                assert(worth(w, spelled, s, t));
                assert(true_when(w, a, s, known_address(v)));
                lemma_subnet_chosen(v, bits as int, v0);
                let rest_is = if as_text(v) is Some { v0 } else { Value::Missing };
                assert(worth(w, rest, s, rest_is));
                if known_address(v) {
                    assert(true_when(w, a, s, true));
                    assert(worth(w, b, s, written_network(v, bits as int)));
                } else {
                    assert(true_when(w, a, s, false));
                }
            }
        }
        r
    }

    /// `subnet()`: the network of the address in a field.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, boxed, s, v0) ==> worth(w, r, s,
                    match subnet_given(q, args_of(*call)) { Some(v) => v, None => v0 }),
    )]
    #[expect(
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss,
        reason = "the range is checked before"
    )]
    pub(in crate::cql) fn subnet(&self, call: &Call, cols: &Columns, boxed: Term) -> Term {
        let Written::Number(bits) = place_of(call, "bits") else {
            return boxed;
        };
        if !matches!(bits, 0..=32) {
            return boxed;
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
        let read = self.read(name.as_str(), cols, written).0;
        proof_decl! { let ghost tested_term = read; }
        let copy = boxed.again();
        proof_decl! { let ghost (second_box, other_box) = (copy, boxed); }
        let built = self.subnet_term(&read, bits as u8, copy, call.at);
        proof_decl! { let ghost made = built; }
        let r = self.hedged(built, hedged, boxed, cols, call.at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, other_box, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, other_box, s, v0) implies worth(w, r, s,
                    match subnet_given(q, args_of(*call)) { Some(v) => v, None => v0 }) by {
                if !(hedged && other(q, "parameter_default"@)) {
                    lemma_field_seen(self.place(*cols), q, w, s, name@);
                    let v = field(q, name@);
                    assert(worth(w, tested_term, s, v));
                    assert(worth(w, second_box, s, v0));
                    assert(worth(w, made, s, match subnet_of(v, bits as int) { Some(x) => x, None => v0 }));
                }
            }
        }
        r
    }
}
