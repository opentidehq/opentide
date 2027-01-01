//! The four keys of two texts and Splunk's order, by each pair of kinds, for
//! [`text_kinds`](super::text_kinds).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{
    blanks, is_hex, octets, sizes_order, sort_number, text_order, whole,
};
#[cfg(verus_keep_ghost)]
use super::patterned::ascii_digit;
#[cfg(verus_keep_ghost)]
use super::text_kinds::*;
#[cfg(verus_keep_ghost)]
use super::text_kinds_read::*;
#[cfg(verus_keep_ghost)]
use super::text_shapes::*;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    digits_value, find, is_exponent, is_number, leading, read_number, split, starts, unsigned,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, Text, key, keys, texts, turned, two_to};
use vstd::prelude::*;

verus! {

// ---- Addresses
pub(in crate::spl) proof fn lemma_spelled(t: Text)
    requires
        spelled(t),
    ensures
        t.len() > 0,
        t[0] == 'i' || t[0] == 'I',
{
    reveal_strlit("inf");
    reveal_strlit("INF");
    reveal_strlit("Inf");
    reveal_strlit("Infinity");
    reveal_strlit("INFINITY");
}

/// A first part of a split by points, before a point.
pub(in crate::spl) proof fn lemma_first_part(s: Text, from: nat)
    requires
        split(s, "."@).len() > 1,
    ensures
        ({
            let p = split(s, "."@)[0];
            &&& p.len() < s.len()
            &&& s.take(p.len() as int) == p
            &&& s[p.len() as int] == '.'
            &&& split(s, "."@) == seq![p] + split(s.skip(p.len() + 1int), "."@)
        }),
{
    reveal_strlit(".");
    let by = "."@;
    match find(s, by, 0) {
        Some(at) if by.len() > 0 && at + by.len() <= s.len() => {
            lemma_found(s, by, 0);
            assert(s.skip(at as int).take(1)[0] == by[0]);
        },
        _ => {},
    }
}

pub(in crate::spl) proof fn lemma_found(s: Text, by: Text, from: nat)
    ensures
        find(s, by, from) matches Some(at) ==> starts(s.skip(at as int), by),
    decreases s.len() + 1 - from,
{
    if from <= s.len() && !starts(s.skip(from as int), by) {
        lemma_found(s, by, from + 1);
    }
}

/// How an address starts.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_address(t: Text)
    requires
        octets(t) is Some,
    ensures
        ({
            let p = split(t, "."@)[0];
            &&& octets(t)->0.len() == 4
            &&& all_digits(p)
            &&& octets(t)->0[0] == digits_value(p)
            &&& p.len() < t.len()
            &&& t.take(p.len() as int) == p
            &&& t[p.len() as int] == '.'
        }),
        '0' <= t[0] <= '9',
        t.len() > 1,
        decimal_start(t) is Some,
        rest(t) == t,
        !negative(t),
        !alone(t),
        !is_hex(unsigned(rest(t))),
{
    let parts = split(t, "."@);
    assert(whole(parts[0]) is Some);
    assert(whole(parts[1]) is Some);
    assert(whole(parts[2]) is Some);
    lemma_first_part(t, 0);
    let p = parts[0];
    let n = p.len();
    lemma_leading(p);
    assert forall|i: int| 0 <= i < n implies '0' <= #[trigger] t[i] <= '9' by {
        assert(t.take(n as int)[i] == p[i]);
    }
    assert('0' <= t[0] <= '9');
    let u = t.skip(n + 1int);
    let tail = split(u, "."@);
    assert(parts == seq![p] + tail);
    assert(tail[0] == parts[1] && tail.len() == 3);
    lemma_first_part(u, 0);
    let q = tail[0];
    lemma_leading(q);
    assert forall|i: int| 0 <= i < q.len() implies '0' <= #[trigger] u[i] <= '9' by {
        assert(u.take(q.len() as int)[i] == q[i]);
    }
    lemma_leading_is(t, n);
    assert(blanks(t) == 0);
    assert(t.skip(0) =~= t);
    assert(unsigned(t) == t);
    // It starts with a decimal number.
    assert(decimal_length(t) > 0) by {
        let more = t.skip(n as int);
        assert(more[0] == '.');
    }
    // It is no number.
    assert(!is_number(t)) by {
        let more = t.skip(n as int);
        assert(more[0] == '.');
        assert(more.skip(1) =~= u);
        lemma_leading_is(u, q.len());
        let left = u.skip(q.len() as int);
        assert(left[0] == '.');
        assert(!is_exponent(left));
    }
    assert(!is_hex(t)) by {
        if n == 1 {
            assert(t[1] == '.');
        } else {
            assert('0' <= t[1] <= '9');
        }
    }
}

// ---- The four keys, going up
/// How two texts stand by their four keys, going up.
pub(in crate::spl) open spec fn up(a: Text, b: Text, more: bool) -> Order {
    opentide_semantics::value::then(
        opentide_semantics::value::then(
            opentide_semantics::value::then(
                opentide_semantics::value::numbers(place_of_text(a), place_of_text(b)),
                one_way(size_key(a), size_key(b), false),
            ),
            one_way(address_key(a), address_key(b), false),
        ),
        texts(text_key(a, more)->Str_0, text_key(b, more)->Str_0),
    )
}

pub(in crate::spl) proof fn lemma_up(a: Text, b: Text, more: bool)
    ensures
        stand_by(natural_keys(a, more), natural_keys(b, more), 4, false) == up(a, b, more),
{
    let x = natural_keys(a, more);
    let y = natural_keys(b, more);
    lemma_unit();
    let unit = two_to(1074) as int;
    let pa = place_of_text(a);
    let pb = place_of_text(b);
    assert((pa * unit < pb * unit <==> pa < pb) && (pa * unit == pb * unit <==> pa == pb))
        by (nonlinear_arith)
        requires
            unit > 0,
    ;
    assert(stand_by(x, y, 0, false) is Tied);
    assert(stand_by(x, y, 1, false) == one_way(x[0], y[0], false));
    assert(stand_by(x, y, 2, false) == opentide_semantics::value::then(
        stand_by(x, y, 1, false),
        one_way(x[1], y[1], false),
    ));
    assert(stand_by(x, y, 3, false) == opentide_semantics::value::then(
        stand_by(x, y, 2, false),
        one_way(x[2], y[2], false),
    ));
    assert(stand_by(x, y, 4, false) == opentide_semantics::value::then(
        stand_by(x, y, 3, false),
        one_way(x[3], y[3], false),
    ));
}

/// Going down turns the order round, where a key that only one text has does not decide.
pub(in crate::spl) proof fn lemma_down(x: Seq<Key>, y: Seq<Key>, n: nat)
    requires
        n <= x.len(),
        n <= y.len(),
        forall|i: int|
            0 <= i < n ==> (#[trigger] x[i] is Missing <==> y[i] is Missing) || !(stand_by(
                x,
                y,
                i as nat,
                false,
            ) is Tied),
    ensures
        stand_by(x, y, n, true) == turned(stand_by(x, y, n, false)),
    decreases n,
{
    if n > 0 {
        lemma_down(x, y, (n - 1) as nat);
        // The trigger of the requirement.
        assert(x[n - 1] is Missing || !(x[n - 1] is Missing));
    }
}

/// Lists of whole numbers stand as the numbers do.
pub(in crate::spl) proof fn lemma_lists(a: Seq<nat>, b: Seq<nat>, x: Seq<Key>, y: Seq<Key>, i: nat)
    requires
        a.len() == b.len(),
        i <= a.len(),
        x == a.map_values(|n: nat| whole_key(n as int)),
        y == b.map_values(|n: nat| whole_key(n as int)),
    ensures
        opentide_semantics::value::key_lists(Key::List(x), y, i) == sizes_order(
            a.skip(i as int),
            b.skip(i as int),
        ),
    decreases a.len() - i,
{
    if i < a.len() {
        lemma_lists(a, b, x, y, i + 1);
        lemma_unit();
        let unit = two_to(1074) as int;
        let m = a[i as int] as int;
        let n = b[i as int] as int;
        assert((m * unit < n * unit <==> m < n) && (m * unit == n * unit <==> m == n))
            by (nonlinear_arith)
            requires
                unit > 0,
        ;
        assert(a.skip(i as int).skip(1) =~= a.skip(i + 1int));
        assert(b.skip(i as int).skip(1) =~= b.skip(i + 1int));
        assert(x[i as int] == whole_key(m));
        assert(y[i as int] == whole_key(n));
        assert(a.skip(i as int)[0] == a[i as int]);
        assert(b.skip(i as int)[0] == b[i as int]);
        assert(keys(x[i as int], y[i as int]) == opentide_semantics::value::numbers(
            m * unit,
            n * unit,
        ));
        assert(opentide_semantics::value::key_lists(Key::List(x), y, i)
            == opentide_semantics::value::then(
            keys(x[i as int], y[i as int]),
            opentide_semantics::value::key_lists(Key::List(x), y, i + 1),
        ));
    } else {
        assert(a.skip(i as int).len() == 0);
        assert(x.len() == a.len() && y.len() == b.len());
        assert(opentide_semantics::value::key_lists(Key::List(x), y, i) is Tied);
    }
}

/// The other way round, both orders turn; of two addresses this is not asked.
pub(in crate::spl) proof fn lemma_flip(a: Text, b: Text, more: bool)
    requires
        in_double(a),
        in_double(b),
        !(octets(a) is Some && octets(b) is Some),
        up(a, b, more) == text_order(a, b),
    ensures
        up(b, a, more) == text_order(b, a),
{
    lemma_number(a);
    lemma_number(b);
    lemma_texts_flip(a, b);
    lemma_texts_flip(text_key(a, more)->Str_0, text_key(b, more)->Str_0);
    // Only one of them has a list of four, or none.
    assert(one_way(address_key(b), address_key(a), false) == turned(
        one_way(address_key(a), address_key(b), false),
    ));
    assert(one_way(size_key(b), size_key(a), false) == turned(
        one_way(size_key(a), size_key(b), false),
    ));
}

// ---- Each pair of texts
pub(in crate::spl) proof fn lemma_two_addresses(a: Text, b: Text, has: spec_fn(Text) -> bool)
    requires
        in_double(a),
        in_double(b),
        kind_of(a) matches Some(k) ==> has(k),
        kind_of(b) matches Some(k) ==> has(k),
        !circles(has),
        octets(a) is Some,
        octets(b) is Some,
    ensures
        up(a, b, goes_on(has)) == text_order(a, b),
{
    lemma_address(a);
    lemma_address(b);
    // No text of the column goes on behind a number.
    lemma_address_kind(a, has);
    assert(!goes_on(has));
    lemma_unit();
    let x = octets(a)->0;
    let y = octets(b)->0;
    let half = two_to(1073) as int;
    let m = x[0] as int;
    let n = y[0] as int;
    assert(((2 * m + 1) * half < (2 * n + 1) * half <==> m < n) && ((2 * m + 1) * half == (2 * n
        + 1) * half <==> m == n)) by (nonlinear_arith)
        requires
            half > 0,
    ;
    let xs = x.map_values(|n: nat| whole_key(n as int));
    let ys = y.map_values(|n: nat| whole_key(n as int));
    lemma_lists(x, y, xs, ys, 0);
    assert(x.skip(0) =~= x);
    assert(y.skip(0) =~= y);
    lemma_texts_flip("1"@, "1"@);
    assert(keys(address_key(a), address_key(b)) == sizes_order(x, y));
}

/// A text without a number has no digit first.
pub(in crate::spl) proof fn lemma_no_number(t: Text)
    requires
        decimal_start(t) is None,
        t.len() > 0,
    ensures
        !('0' <= t[0] <= '9'),
        t[0] == '-' && t.len() > 1 ==> !('0' <= t[1] <= '9'),
{
    if '0' <= t[0] <= '9' || (t[0] == '-' && t.len() > 1 && '0' <= t[1] <= '9') {
        assert(blanks(t) == 0);
        assert(t.skip(0) =~= t);
        let u = unsigned(t);
        assert('0' <= u[0] <= '9');
        assert(leading(u) > 0);
        assert(decimal_length(u) > 0);
    }
}

#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_number_and_none(a: Text, b: Text, has: spec_fn(Text) -> bool)
    requires
        in_double(a),
        in_double(b),
        kind_of(a) matches Some(k) ==> has(k),
        kind_of(b) matches Some(k) ==> has(k),
        !circles(has),
        decimal_start(a) is Some,
        decimal_start(b) is None,
    ensures
        up(a, b, goes_on(has)) == text_order(a, b),
{
    lemma_number(a);
    lemma_number(b);
    lemma_starts_number(a);
    if octets(b) is Some {
        lemma_address(b);
    }
    if octets(a) is Some {
        lemma_address(a);
    }
    assert(!alone(b));
    let pa = place_of_text(a);
    assert(pa == 1 || pa == 3);
    assert(text_order(a, b) == texts(a, b));
    lemma_below_minus(b);
    if b.len() == 0 {
        reveal_strlit("0");
        assert(place_of_text(b) == 0);
    } else {
        lemma_no_number(b);
        assert((b[0] as int) != ('0' as int));
        lemma_below_zero(b);
        if b[0] >= '0' {
            lemma_texts_first(a, b);
        } else {
            // It is early.
            assert(!plain(b)) by {
                if plain(b) {
                    assert(b[0] == '-' && counts(b.skip(1)));
                    assert(b.skip(1)[0] == b[1]);
                }
            }
            assert(!all_digits(b)) by {
                lemma_leading(b);
                if all_digits(b) {
                    assert('0' <= b[0] <= '9');
                }
            }
            if spelled(b) {
                lemma_spelled(b);
            }
            assert(!unread(b));
            assert(kind_of(b) == Some("early"@));
            // So the number has no mark.
            if marked(a) {
                assert(!all_digits(a)) by {
                    lemma_leading(a);
                    if all_digits(a) {
                        assert('0' <= a[0] <= '9');
                    }
                }
                assert(!plain(a)) by {
                    if plain(a) && a[0] == '-' {
                        assert(counts(a.skip(1)));
                        assert(a.skip(1)[0] == a[1]);
                    }
                }
                if spelled(a) {
                    lemma_spelled(a);
                }
                assert(!unread(a));
                assert(huge(a) == false);
                assert(false);
            }
            if '0' <= a[0] <= '9' {
                lemma_texts_first(b, a);
                assert(rest(a) == a);
                assert(!negative(a));
            } else {
                assert(a[0] == '-');
                let body = a.skip(1);
                assert(rest(a) == a);
                assert(unsigned(a) == body);
                lemma_decimal_bound(body);
                assert(body[0] == a[1]);
                assert(a[1] != '.');
                assert(negative(a)) by {
                    if a[1] != '0' {
                        lemma_zeros(body);
                        assert(zeros(body) == 0);
                        assert(past_zeros(body) =~= body);
                        assert(nonzero(body));
                    } else {
                        assert(!starts_zero(body));
                    }
                }
                if texts(b, "-:"@) is Before {
                    if b[0] < '-' {
                        lemma_texts_first(b, a);
                    } else if b.len() == 1 {
                        assert(a.take(1) =~= b);
                        lemma_texts_prefix(b, a);
                    } else {
                        lemma_texts_second(b, a);
                    }
                    lemma_texts_flip(b, a);
                } else {
                    if b[0] == '-' {
                        lemma_texts_second(a, b);
                    } else {
                        lemma_texts_first(a, b);
                    }
                }
            }
        }
    }
}

pub(in crate::spl) proof fn lemma_no_numbers(a: Text, b: Text, more: bool)
    requires
        in_double(a),
        in_double(b),
        decimal_start(a) is None,
        decimal_start(b) is None,
    ensures
        up(a, b, more) == text_order(a, b),
{
    lemma_number(a);
    lemma_number(b);
    if octets(a) is Some {
        lemma_address(a);
    }
    if octets(b) is Some {
        lemma_address(b);
    }
    reveal_strlit("0");
    reveal_strlit("-:");
    assert(texts("-:"@, "0"@) is Before);
    lemma_texts_flip("-:"@, "0"@);
    let minus = "-:"@;
    let zero = "0"@;
    lemma_texts_flip(a, b);
    let pa = place_of_text(a);
    let pb = place_of_text(b);
    // Of two places, the first has the text that is before.
    if pa < pb {
        if pa == 0 {
            lemma_texts_below(a, b, minus);
        } else {
            lemma_texts_below(a, b, zero);
        }
    } else if pb < pa {
        if pb == 0 {
            lemma_texts_below(b, a, minus);
        } else {
            lemma_texts_below(b, a, zero);
        }
    }
    assert(text_key(a, more) == Key::Str(a));
    assert(text_key(b, more) == Key::Str(b));
}

/// An address is of one of the two kinds of addresses.
pub(in crate::spl) proof fn lemma_address_kind(a: Text, has: spec_fn(Text) -> bool)
    requires
        in_double(a),
        kind_of(a) matches Some(k) ==> has(k),
        !circles(has),
        octets(a) is Some,
    ensures
        a.len() > 1 && a[0] == '0' && ascii_digit(a[1]) ==> has("padded address"@),
        !(a.len() > 1 && a[0] == '0' && ascii_digit(a[1])) ==> has("address"@),
{
    lemma_address(a);
    assert(!all_digits(a)) by {
        let n = split(a, "."@)[0].len();
        lemma_leading(a);
        if all_digits(a) {
            assert('0' <= a[n as int] <= '9');
        }
    }
    assert(!plain(a)) by {
        let n = split(a, "."@)[0].len();
        if plain(a) {
            if a[0] != '-' && a != seq!['0'] {
                lemma_leading(a);
                assert('0' <= a[n as int] <= '9');
            }
        }
    }
    if spelled(a) {
        lemma_spelled(a);
    }
    if unread(a) {
        assert(has("unread"@));
        assert(false);
    }
}

/// An address beside a text with a number that is none.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_address_and_number(a: Text, b: Text, has: spec_fn(Text) -> bool)
    requires
        in_double(a),
        in_double(b),
        kind_of(a) matches Some(k) ==> has(k),
        kind_of(b) matches Some(k) ==> has(k),
        !circles(has),
        octets(a) is Some,
        octets(b) is None,
        decimal_start(b) is Some,
    ensures
        up(a, b, goes_on(has)) == text_order(a, b),
{
    lemma_address(a);
    lemma_number(a);
    lemma_number(b);
    lemma_starts_number(b);
    lemma_unit();
    // What the address is.
    lemma_address_kind(a, has);
    let padded = a.len() > 1 && a[0] == '0' && ascii_digit(a[1]);
    lemma_start(a);
    assert(sort_number(a)->0 == (
        read_number(decimal_start(a)->0)->0,
        decimal_start(a)->0.len() == rest(a).len(),
    ));
    let four = octets(a)->0;
    let first = four[0] as int;
    assert(four[0] < 0x10_0000_0000_0000);
    let half = two_to(1073) as int;
    let unit = two_to(1074) as int;
    let m = amount(a);
    let n = amount(b);
    assert(first * unit <= m < (first + 1) * unit);
    assert(size_key(a) == Key::Number((2 * first + 1) * half));
    assert(size_key(b) == Key::Number(n));
    assert(first * unit <= (2 * first + 1) * half < (first + 1) * unit && first * unit >= 0)
        by (nonlinear_arith)
        requires
            unit == 2 * half,
            half > 0,
            first >= 0,
    ;
    assert(place_of_text(a) == 3);
    if all_digits(b) && plain(b) {
        assert(!padded);
        assert(b[0] != '-') by {
            lemma_leading(b);
            assert('0' <= b[0] <= '9');
        }
        assert(rest(b) == b);
        assert(!negative(b));
        assert(place_of_text(b) == 3);
        // The value of the whole number.
        let value = digits_value(b);
        assert(unsigned(b) == b);
        assert(!is_hex(b)) by {
            lemma_leading(b);
            if b.len() > 2 {
                assert('0' <= b[1] <= '9');
            }
        }
        assert(b.skip(b.len() as int).len() == 0);
        assert(is_number(b));
        lemma_start(b);
        assert(decimal_start(b)->0 =~= b);
        assert((sort_number(b)->0).0 == read_number(b)->0);
        if value <= 0x7fff_ffff_ffff_ffff {
            assert(read_number(b) == Some(
                opentide_semantics::value::Value::Int(value as i64 as int),
            ));
            assert(n == value * unit);
            let v = value as int;
            assert(((2 * first + 1) * half < v * unit <==> first < v) && (2 * first + 1) * half != v
                * unit && (first < v ==> m < v * unit) && (v < first ==> v * unit < m))
                by (nonlinear_arith)
                requires
                    unit == 2 * half,
                    half > 0,
                    first * unit <= m < (first + 1) * unit,
            ;
            if v == first && m == v * unit {
                // The number is the start of the address.
                let p = split(a, "."@)[0];
                lemma_leading(p);
                assert(b.len() == 1 || b[0] != '0') by {
                    if b != seq!['0'] {
                        assert(counts(b));
                    }
                }
                assert(p.len() == 1 || p[0] != '0') by {
                    if p.len() > 1 {
                        assert(a.take(p.len() as int)[0] == p[0]);
                        assert(a.take(p.len() as int)[1] == p[1]);
                        assert('0' <= p[1] <= '9');
                    }
                }
                lemma_digits_one(b, p);
                lemma_texts_prefix(b, a);
                lemma_texts_flip(b, a);
            }
        } else {
            let bound = 0x10_0000_0000_0000int;
            assert(n >= bound * unit);
            assert((2 * first + 1) * half < bound * unit && m < bound * unit) by (nonlinear_arith)
                requires
                    unit == 2 * half,
                    half > 0,
                    first < bound,
                    m < (first + 1) * unit,
            ;
        }
    } else {
        // It is a whole number below 0.
        if spelled(b) {
            lemma_spelled(b);
        }
        assert(plain(b)) by {
            if !plain(b) {
                assert(has("number"@) || has("huge"@) || has("started"@) || has("signed"@) || has(
                    "signed started"@,
                ) || has("unread"@));
            }
        }
        assert(b[0] == '-' && counts(b.skip(1))) by {
            if b == seq!['0'] {
                lemma_leading_is(b, 1);
            }
            if b[0] != '-' && b != seq!['0'] {
                assert(counts(b));
            }
        }
        assert(rest(b) == b);
        let body = b.skip(1);
        assert(unsigned(b) == body);
        assert(nonzero(body)) by {
            lemma_zeros(body);
            assert(zeros(body) == 0);
            assert(past_zeros(body) =~= body);
        }
        assert(negative(b));
        assert(place_of_text(b) == 1);
        assert(n < 0);
    }
}

pub(in crate::spl) proof fn lemma_kind_of_number(t: Text, has: spec_fn(Text) -> bool)
    requires
        in_double(t),
        kind_of(t) matches Some(k) ==> has(k),
        !circles(has),
        decimal_start(t) is Some,
        octets(t) is None,
    ensures
        all_digits(t) ==> alone(t),
        plain(t) ==> alone(t),
        !alone(t) ==> kind_of(t) == Some(
            if marked(t) {
                "signed started"@
            } else {
                "started"@
            },
        ),
        alone(t) && !plain(t) ==> (has("number"@) || has("huge"@) || has("signed"@)),
{
    lemma_starts_number(t);
    if all_digits(t) {
        lemma_leading(t);
        assert('0' <= t[0] <= '9');
        assert(rest(t) == t);
        assert(unsigned(t) == t);
        assert(t.skip(t.len() as int).len() == 0);
        assert(is_number(t));
    }
    if plain(t) {
        if t == seq!['0'] {
            lemma_leading_is(t, 1);
        } else if t[0] == '-' {
            let body = t.skip(1);
            assert(rest(t) == t);
            assert(unsigned(t) == body);
            assert(body.skip(body.len() as int).len() == 0);
            assert(is_number(t));
        } else {
            assert(t.skip(0) =~= t);
        }
    }
    if spelled(t) {
        lemma_spelled(t);
    }
    if !all_digits(t) && !plain(t) && unread(t) {
        assert(has("unread"@));
        assert(false);
    }
}

#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_two_numbers(a: Text, b: Text, has: spec_fn(Text) -> bool)
    requires
        in_double(a),
        in_double(b),
        kind_of(a) matches Some(k) ==> has(k),
        kind_of(b) matches Some(k) ==> has(k),
        !circles(has),
        octets(a) is None,
        octets(b) is None,
        decimal_start(a) is Some,
        decimal_start(b) is Some,
        goes_on(has) ==> !long(a) && !long(b),
    ensures
        up(a, b, goes_on(has)) == text_order(a, b),
{
    lemma_number(a);
    lemma_number(b);
    lemma_kind_of_number(a, has);
    lemma_kind_of_number(b, has);
    let m = amount(a);
    let n = amount(b);
    assert(size_key(a) == Key::Number(m));
    assert(size_key(b) == Key::Number(n));
    let more = goes_on(has);
    let ta = text_key(a, more)->Str_0;
    let tb = text_key(b, more)->Str_0;
    lemma_texts_flip("1"@, "1"@);
    lemma_texts_flip(a, b);
    if m == n {
        assert(place_of_text(a) == place_of_text(b));
        if more {
            // A number alone is a plain one here.
            assert(alone(a) ==> plain(a));
            assert(alone(b) ==> plain(b));
            assert(ta == a && tb == b);
            if alone(a) && alone(b) {
                lemma_plain_told(a, b);
            }
        } else {
            assert(alone(a) && alone(b));
            assert(ta == "1"@ && tb == "1"@);
        }
    }
}

/// Going up, by each pair of kinds.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_up_is(a: Text, b: Text, has: spec_fn(Text) -> bool)
    requires
        in_double(a),
        in_double(b),
        kind_of(a) matches Some(k) ==> has(k),
        kind_of(b) matches Some(k) ==> has(k),
        !circles(has),
        goes_on(has) ==> !long(a) && !long(b),
    ensures
        up(a, b, goes_on(has)) == text_order(a, b),
{
    hide(up);
    hide(text_order);
    hide(kind_of);
    hide(circles);
    hide(in_double);
    hide(goes_on);
    hide(long);
    lemma_has_number(a);
    lemma_has_number(b);
    if octets(a) is Some && octets(b) is Some {
        lemma_two_addresses(a, b, has);
    } else if decimal_start(a) is None && decimal_start(b) is None {
        lemma_no_numbers(a, b, goes_on(has));
    } else if decimal_start(b) is None {
        lemma_number_and_none(a, b, has);
    } else if decimal_start(a) is None {
        lemma_number_and_none(b, a, has);
        lemma_flip(b, a, goes_on(has));
    } else if octets(a) is Some {
        lemma_address_and_number(a, b, has);
    } else if octets(b) is Some {
        lemma_address_and_number(b, a, has);
        lemma_flip(b, a, goes_on(has));
    } else {
        lemma_two_numbers(a, b, has);
    }
}

pub(in crate::spl) proof fn lemma_has_number(t: Text)
    ensures
        octets(t) is Some ==> decimal_start(t) is Some,
{
    if octets(t) is Some {
        lemma_address(t);
    }
}

#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_down_texts(a: Text, b: Text, has: spec_fn(Text) -> bool)
    requires
        in_double(a),
        in_double(b),
        kind_of(a) matches Some(k) ==> has(k),
        kind_of(b) matches Some(k) ==> has(k),
        !circles(has),
    ensures
        stand_by(natural_keys(a, goes_on(has)), natural_keys(b, goes_on(has)), 4, true) == turned(
            stand_by(natural_keys(a, goes_on(has)), natural_keys(b, goes_on(has)), 4, false),
        ),
{
    hide(in_double);
    hide(kind_of);
    hide(circles);
    hide(alone);
    hide(goes_on);
    hide(octets);
    hide(decimal_start);
    hide(sort_number);
    hide(texts);
    hide(size_key);
    let x = natural_keys(a, goes_on(has));
    let y = natural_keys(b, goes_on(has));
    lemma_sized(a);
    lemma_sized(b);
    lemma_unit();
    assert(stand_by(x, y, 0, false) is Tied);
    assert(stand_by(x, y, 1, false) == one_way(x[0], y[0], false));
    assert(stand_by(x, y, 2, false) == opentide_semantics::value::then(
        stand_by(x, y, 1, false),
        one_way(x[1], y[1], false),
    ));
    // A size that only one text has is behind a place that tells them apart.
    if (x[1] is Missing) != (y[1] is Missing) {
        let unit = two_to(1074) as int;
        let pa = place_of_text(a);
        let pb = place_of_text(b);
        assert(pa != pb);
        assert(pa * unit != pb * unit) by (nonlinear_arith)
            requires
                unit > 0,
                pa != pb,
        ;
        assert(!(stand_by(x, y, 1, false) is Tied));
    }
    // The first two keys tell an address from all else.

    if (x[2] is Missing) != (y[2] is Missing) {
        if octets(a) is Some {
            lemma_address_apart(a, b, has);
        } else {
            lemma_address_apart(b, a, has);
            assert(turned(one_way(x[0], y[0], false)) == one_way(y[0], x[0], false));
            assert(turned(one_way(x[1], y[1], false)) == one_way(y[1], x[1], false));
        }
        assert(!(stand_by(x, y, 2, false) is Tied));
    }
    assert forall|i: int| 0 <= i < 4 implies (#[trigger] x[i] is Missing <==> y[i] is Missing) || !(
    stand_by(x, y, i as nat, false) is Tied) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3);
    }
    lemma_down(x, y, 4);
}

/// A text has a size where it has a number.
pub(in crate::spl) proof fn lemma_sized(t: Text)
    requires
        in_double(t),
    ensures
        size_key(t) is Missing <==> decimal_start(t) is None,
        size_key(t) is Missing || size_key(t) is Number,
{
    lemma_number(t);
    lemma_has_number(t);
}

/// The place or the size of an address is not that of a text that is none.
pub(in crate::spl) proof fn lemma_address_apart(a: Text, b: Text, has: spec_fn(Text) -> bool)
    requires
        in_double(a),
        in_double(b),
        kind_of(a) matches Some(k) ==> has(k),
        kind_of(b) matches Some(k) ==> has(k),
        !circles(has),
        octets(a) is Some,
        octets(b) is None,
    ensures
        !(one_way(natural_keys(a, goes_on(has))[0], natural_keys(b, goes_on(has))[0], false) is Tied
            && one_way(
            natural_keys(a, goes_on(has))[1],
            natural_keys(b, goes_on(has))[1],
            false,
        ) is Tied),
{
    lemma_address(a);
    lemma_number(b);
    lemma_unit();
    let unit = two_to(1074) as int;
    let half = two_to(1073) as int;
    let pa = place_of_text(a);
    let pb = place_of_text(b);
    assert(pa == 3);
    assert(pa * unit == pb * unit <==> pa == pb) by (nonlinear_arith)
        requires
            unit > 0,
    ;
    if pb == 3 {
        let first = octets(a)->0[0] as int;
        lemma_address_and_number(a, b, has);
        let n = amount(b);
        assert(size_key(b) == Key::Number(n));
        if all_digits(b) && plain(b) {
            lemma_whole_amount(b);
            let value = digits_value(b) as int;
            if value <= 0x7fff_ffff_ffff_ffff {
                assert((2 * first + 1) * half != value * unit) by (nonlinear_arith)
                    requires
                        unit == 2 * half,
                        half > 0,
                ;
            } else {
                let bound = 0x10_0000_0000_0000int;
                assert(octets(a)->0[0] < 0x10_0000_0000_0000);
                assert((2 * first + 1) * half < bound * unit) by (nonlinear_arith)
                    requires
                        unit == 2 * half,
                        half > 0,
                        first < bound,
                ;
            }
        } else {
            lemma_address_kind(a, has);
            lemma_below_nought(b, has);
            assert(false);
        }
    }
}

/// Beside an address, a number that is not whole digits is below 0.
pub(in crate::spl) proof fn lemma_below_nought(b: Text, has: spec_fn(Text) -> bool)
    requires
        in_double(b),
        kind_of(b) matches Some(k) ==> has(k),
        has("address"@) || has("padded address"@),
        !circles(has),
        octets(b) is None,
        decimal_start(b) is Some,
        !(all_digits(b) && plain(b)),
    ensures
        negative(b),
{
    lemma_starts_number(b);
    if spelled(b) {
        lemma_spelled(b);
    }
    assert(plain(b)) by {
        if !plain(b) {
            assert(has("number"@) || has("huge"@) || has("started"@) || has("signed"@) || has(
                "signed started"@,
            ) || has("unread"@));
        }
    }
    assert(b[0] == '-' && counts(b.skip(1))) by {
        if b == seq!['0'] {
            lemma_leading_is(b, 1);
        }
        if b[0] != '-' && b != seq!['0'] {
            assert(counts(b));
        }
    }
    assert(rest(b) == b);
    let body = b.skip(1);
    assert(nonzero(body)) by {
        lemma_zeros(body);
        assert(zeros(body) == 0);
        assert(past_zeros(body) =~= body);
    }
}

} // verus!
