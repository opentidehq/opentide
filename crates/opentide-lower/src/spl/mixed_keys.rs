//! What is claimed of the four keys that [`mixed`](super::mixed) makes of a text, and that the
//! module's order by them is the order of the written meaning.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{blanks, is_hex, key_order, octets, whole};
#[cfg(verus_keep_ghost)]
use super::mixed_hex::{lemma_sorting_keyed, sorting_worth};
#[cfg(verus_keep_ghost)]
use super::mixed_said::{address_worth, lemma_address_keyed};
#[cfg(verus_keep_ghost)]
use super::text_kinds::{
    address_key, circles, goes_on, kind_of, lemma_natural_order, natural_keys, place_of_text,
    size_key, stand_by, whole_key,
};
#[cfg(verus_keep_ghost)]
use super::text_shapes::*;
#[cfg(verus_keep_ghost)]
use crate::form::Predicate;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::says;
#[cfg(verus_keep_ghost)]
use crate::told::doubles::{
    SIGN, lemma_more_doublings, lemma_more_rounded, lemma_nearest_parts, lemma_scaled, lemma_small,
    size_of,
};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, tells};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{By, places};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, over_elements, pred, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{
    Operation, arithmetic, doublings, nearest, nearest_size, rounded,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::lemma_pred;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{is_number, leading, unsigned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, Text, Value, key, listed, scaled, texts, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, Half, Place};
use vstd::prelude::*;

verus! {

// ---- The half after an address's first number
/// The double 0.5.
pub(in crate::spl) spec const HALF: u64 = 0x3FE0_0000_0000_0000u64;

/// A whole number below 2^52 and a half is a double, half that of twice it and one.
#[verifier::spinoff_prover]
proof fn lemma_halved(k: nat)
    requires
        k < 0x10_0000_0000_0000,
    ensures
        nearest((2 * k + 1) as int, 2) is Some,
        scaled(nearest((2 * k + 1) as int, 2)->0) == (2 * k + 1) * two_to(1073),
{
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(53) == 0x20_0000_0000_0000) by (compute);
    assert(two_to(63) == 0x8000_0000_0000_0000) by (compute);
    let m = (2 * k + 1) as nat;
    let unit = two_to(1074);
    let half = two_to(1073);
    assert(unit == 2 * half);
    opentide_semantics::one_double::lemma_two_grows(53, 1074);
    let units = m * unit;
    assert(units >= two_to(53)) by (nonlinear_arith)
        requires
            units == m * unit,
            m >= 1,
            unit >= two_to(53),
    ;
    lemma_small(m);
    let (p, r) = lemma_nearest_parts(m);
    assert(doublings(units, 1) == 1 + doublings(units, 2));
    let q = doublings(units, 2);
    let x = two_to(q);
    assert(two_to(p) == 2 * x);
    assert(2 * x == two_to(p));
    let size = nearest_size(m, 1);
    assert(nearest_size(m, 2) == q * two_to(52) + r);
    let less = nearest_size(m, 2);
    assert(less == size - two_to(52));
    // A smaller power of 2 halves it.
    let whole = two_to(52);
    let power = size / whole;
    let digits = size % whole;
    assert(power >= 2 && (less / whole) == power - 1 && less % whole == digits) by (nonlinear_arith)
        requires
            size == p * whole + r,
            less == size - whole,
            p >= 1,
            r >= whole,
            power == size / whole,
            digits == size % whole,
            whole == 0x10_0000_0000_0000,
    ;
    let low = two_to((power - 2) as nat);
    assert(two_to((power - 1) as nat) == 2 * low);
    assert((whole + digits) * (2 * low) == 2 * ((whole + digits) * low)) by (nonlinear_arith);
    assert(size_of(size) == 2 * size_of(less));
    assert(2 * size_of(less) == m * (2 * half));
    assert(m * (2 * half) == 2 * (m * half)) by (nonlinear_arith);
    assert(size_of(less) == m * half);
    assert(m as int == 2 * k + 1);
    assert(less < 2047 * two_to(52));
    assert(less < SIGN);
    lemma_scaled(less as u64);
}

/// The first number of an address, and a half more.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_half_added(k: nat, first: Value)
    requires
        k < 0x10_0000_0000_0000,
        first == super::mixed_said::double_of(k),
    ensures
        arithmetic(Operation::Add, first, Value::Real(HALF)) == Value::Real(
            nearest((2 * k + 1) as int, 2)->0,
        ),
        key(Value::Real(nearest((2 * k + 1) as int, 2)->0)) == Key::Number(
            ((2 * k + 1) * two_to(1073)) as int,
        ),
{
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(53) == 0x20_0000_0000_0000) by (compute);
    assert(two_to(63) == 0x8000_0000_0000_0000) by (compute);
    let unit = two_to(1074);
    let h = two_to(1073);
    assert(unit == 2 * h);
    opentide_semantics::one_double::lemma_two_grows(53, 1073);
    crate::told::doubles::lemma_whole_double(k, 1);
    assert(k * 1 == k);
    assert(scaled(HALF) == h) by {
        lemma_scaled(HALF);
        assert(HALF as nat / two_to(52) == 1022);
        assert(HALF as nat % two_to(52) == 0);
        crate::told::doubles::lemma_two_to_add(52, 1021);
    }
    lemma_halved(k);
    let c = (h * unit) as nat;
    let m = (2 * k + 1) as nat;
    assert(c > 0) by (nonlinear_arith)
        requires
            c == h * unit,
            h >= 1,
            unit >= 1,
    ;
    assert((k * unit) * unit + h * unit == m * c) by (nonlinear_arith)
        requires
            unit == 2 * h,
            m == 2 * k + 1,
            c == h * unit,
    ;
    assert(unit * unit == 2 * c) by (nonlinear_arith)
        requires
            unit == 2 * h,
            c == h * unit,
    ;
    // The fraction has `c` on both its sides.
    let units = m * unit;
    assert((m * c) * unit == units * c) by (nonlinear_arith)
        requires
            units == m * unit,
    ;
    lemma_more_doublings(units, 2, c);
    let q = doublings(units, 2);
    let by = (2 * two_to(q)) as nat;
    opentide_semantics::one_double::lemma_two_grows(q, q);
    lemma_more_rounded(units, by, c);
    assert((2 * c) * two_to(q) == by * c) by (nonlinear_arith)
        requires
            by == 2 * two_to(q),
    ;
    assert(nearest_size(m * c, 2 * c) == nearest_size(m, 2));
    assert(m * c >= 0 && ((m * c) as int) >= 0);
}

// ---- What the keys are worth
/// The text that is the last key.
pub(in crate::spl) open spec fn text_worth(t: Text, more: bool) -> Value {
    Value::Str(
        if decimal_start(t) is Some && !more {
            "1"@
        } else {
            t
        },
    )
}

/// The size of a text that is a number, or of an address.
pub(in crate::spl) open spec fn size_worth(v: Value) -> Value {
    match v {
        Value::Str(t) => match octets(t) {
            Some(four) => Value::Real(nearest((2 * four[0] + 1) as int, 2)->0),
            None => sorting_worth(v),
        },
        _ => Value::Missing,
    }
}

/// The values of the four keys.
pub(in crate::spl) open spec fn natural_worth(v: Value, more: bool) -> Seq<Value> {
    match v {
        Value::Str(t) => seq![
            Value::Int(place_of_text(t)),
            size_worth(v),
            address_worth(v),
            text_worth(t, more),
        ],
        _ => seq![Value::Missing, Value::Missing, Value::Missing, Value::Missing],
    }
}

/// The keys of a field, all missing where it is.
pub(in crate::spl) open spec fn keys_of_field(a: Option<Text>, more: bool) -> Seq<Key> {
    match a {
        Some(t) => natural_keys(t, more),
        None => seq![Key::Missing, Key::Missing, Key::Missing, Key::Missing],
    }
}

/// So they have the keys of [`natural_keys`].
pub(in crate::spl) proof fn lemma_natural_keys(t: Text, more: bool)
    requires
        in_double(t),
    ensures
        natural_worth(Value::Str(t), more).map_values(|v: Value| key(v)) =~= natural_keys(t, more),
{
    let worth = natural_worth(Value::Str(t), more);
    let keys = natural_keys(t, more);
    super::mixed_kinds::lemma_not_long(t);
    assert(key(worth[0]) == keys[0]);
    assert(key(worth[1]) == size_key(t)) by {
        lemma_sorting_keyed(t);
        if let Some(four) = octets(t) {
            lemma_address_small(t);
            lemma_half_added(four[0], super::mixed_said::double_of(four[0]));
        }
    }
    assert(key(worth[2]) == address_key(t)) by {
        lemma_address_keyed(t);
    }
    assert(key(worth[3]) == keys[3]);
}

/// The numbers of an address of a text that a double holds are below 2^52.
pub(in crate::spl) proof fn lemma_address_small(t: Text)
    requires
        in_double(t),
        octets(t) is Some,
    ensures
        octets(t)->0.len() == 4,
        octets(t)->0[0] < 0x10_0000_0000_0000,
{
    super::mixed_said::lemma_address_part(t, 1);
}

// ---- The order
/// The module's order by four keys, each with what lacks it last and all one way, is that of
/// [`stand_by`].
proof fn lemma_places(order: Seq<By>, a: Seq<Key>, b: Seq<Key>, down: bool, n: nat)
    requires
        order.len() == 4,
        a.len() == 4,
        b.len() == 4,
        n <= 4,
        forall|i: int|
            0 <= i < 4 ==> !((#[trigger] order[i]).missing is First) && (order[i].dir is Desc)
                == down,
    ensures
        places(order, a, b, n) == stand_by(a, b, n, down),
    decreases n,
{
    if n > 0 {
        lemma_places(order, a, b, down, (n - 1) as nat);
        assert(!(order[n - 1].missing is First));
    }
}

/// Two rows of a column without a circle stand by the four keys of the module's order as Splunk's
/// `sort` says, one that lacks the field last.
pub(in crate::spl) proof fn lemma_natural_joined(
    order: Seq<By>,
    a: Option<Text>,
    b: Option<Text>,
    has: spec_fn(Text) -> bool,
    down: bool,
)
    requires
        order.len() == 4,
        forall|i: int|
            0 <= i < 4 ==> !((#[trigger] order[i]).missing is First) && (order[i].dir is Desc)
                == down,
        a matches Some(t) ==> in_double(t) && (kind_of(t) matches Some(k) ==> has(k)),
        b matches Some(t) ==> in_double(t) && (kind_of(t) matches Some(k) ==> has(k)),
        !circles(has),
    ensures
        places(order, keys_of_field(a, goes_on(has)), keys_of_field(b, goes_on(has)), 4)
            == key_order(a, b, down),
{
    let more = goes_on(has);
    let (x, y) = (keys_of_field(a, more), keys_of_field(b, more));
    lemma_places(order, x, y, down, 4);
    match (a, b) {
        (Some(s), Some(t)) => {
            lemma_natural_order(s, t, has, down);
        },
        _ => {
            reveal_with_fuel(stand_by, 5);
        },
    }
}

// ---- A predicate that is never undecided
/// Whether a predicate is true or false wherever it stands, and never unknown.
pub(in crate::spl) open spec fn known_at(w: World, r: Predicate, at: Scope) -> bool {
    forall|p: means::Predicate, here: Scope| #[trigger]
        says(r.formal(), p) && #[trigger] alike(here, at) ==> (pred(w, p, here) matches Ok(t) && !(
        t is Unknown))
}

/// `not` of what is never unknown is true exactly where that is not.
pub(in crate::spl) proof fn lemma_not_known(
    w: World,
    at: Scope,
    r: Predicate,
    of: Predicate,
    holds: bool,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Not(q) && says(of.formal(), *q)),
        crate::told::true_when(w, of, at, holds),
        known_at(w, of, at),
    ensures
        crate::told::true_when(w, r, at, !holds),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        !holds,
    ) by {
        let q = *p->Not_0;
        assert(tells(w, q, at, holds));
        reveal(tells);
        assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, p, here) matches Ok(
            t,
        ) && (t is True <==> !holds)) by {
            assert(pred(w, q, here) matches Ok(s) && !(s is Unknown));
            lemma_pred(w, q, here);
            lemma_pred(w, p, here);
        }
    }
}

// ---- A witness
/// `10 a` meets [`in_double`], but for the two patterns that no lemma reads (`HUGE` has `{3,}`,
/// which the pattern engine's rows do not write): what a double holds of it.
proof fn check_ten_a()
    ensures
        !found_by(super::mixed::HUGE@, "10 a"@) && !found_by(super::mixed::LONG_HEX@, "10 a"@)
            ==> in_double("10 a"@),
{
    reveal_strlit("10 a");
    reveal_strlit("10");
    let t = "10 a"@;
    assert(t =~= seq!['1', '0', ' ', 'a']);
    assert(blanks(t) == 0);
    assert(rest(t) =~= t);
    assert(unsigned(t) == t);
    assert(leading(t) == 2) by {
        assert(t.skip(1) =~= seq!['0', ' ', 'a']);
        assert(t.skip(1).skip(1) =~= seq![' ', 'a']);
        reveal_with_fuel(leading, 4);
    }
    assert(t.skip(2) =~= seq![' ', 'a']);
    assert(decimal_length(t) == 2);
    let ten = "10"@;
    assert(decimal_start(t) == Some(ten)) by {
        assert(t.take(2) =~= ten);
    }
    assert(whole(ten) == Some(10nat)) by {
        assert(ten =~= seq!['1', '0']);
        assert(ten.skip(1) =~= seq!['0']);
        assert(ten.skip(1).skip(1) =~= Seq::<char>::empty());
        reveal_with_fuel(leading, 4);
        reveal_with_fuel(opentide_semantics::text::digits_value, 4);
        assert(ten.drop_last() =~= seq!['1']);
        assert(seq!['1'].drop_last() =~= Seq::<char>::empty());
    }
    assert(opentide_semantics::text::read_number(ten) == Some(Value::Int(10))) by {
        super::mixed_said::lemma_digits_cast(ten, 10);
        assert(unsigned(ten) == ten);
        assert(ten.skip(2) =~= Seq::<char>::empty());
        assert(ten =~= seq!['1', '0']);
        assert(ten.skip(1) =~= seq!['0']);
        assert(ten.skip(1).skip(1) =~= Seq::<char>::empty());
        reveal_with_fuel(leading, 4);
        assert(leading(ten) == 2);
        assert(is_number(ten));
    }
    let unit = two_to(1074) as int;
    crate::told::doubles::lemma_two_to_above(1074);
    assert(0 < 10 * unit < 0x20_0000_0000_0000 * unit) by (nonlinear_arith)
        requires
            unit > 0,
    ;
    assert(counts(past_zeros(t))) by {
        assert(zeros(t) == 0);
        assert(past_zeros(t) =~= t);
    }
    assert(!is_hex(t));
    assert(octets(t) is None) by {
        reveal_strlit(".");
        assert("."@ =~= seq!['.']);
        super::mixed_said::lemma_find_char(t, '.', 0);
        assert(opentide_semantics::text::find(t, "."@, 0) is None);
        assert(opentide_semantics::text::split(t, "."@).len() == 1);
    }
    assert(!all_digits(t));
}

} // verus!
