//! What a sort compares, and how the keys of one field stand two values: as the page
//! of `sort()` does (`stages::rows::stand`).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::stages::read::orders::{compared_by, plain};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{fits, read_number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, Record, Value, key, keys, one, scaled, then, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, Fraction, Kind, Place};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::held::numeral;
#[cfg(verus_keep_ghost)]
use super::super::meaning::millis;
#[cfg(verus_keep_ghost)]
use super::super::stages::Asked;
#[cfg(verus_keep_ghost)]
use super::super::stages::rows::{self, ReadAs, by_field, by_fields, sorted_before, stand};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, Events, number_of, there};
#[cfg(verus_keep_ghost)]
use super::super::transform::Compared;
#[cfg(verus_keep_ghost)]
use super::Says;
#[cfg(verus_keep_ghost)]
use super::sorts::{by_sources, seen};
#[cfg(verus_keep_ghost)]
use super::ways::{
    Way, all_of, all_parts, in_letters, lemma_as_many, missing_at, number_key, parts, tie,
    values_of,
};
#[cfg(verus_keep_ghost)]
use super::{Before, Shape, a_time, asked, event_of, firsts, fit, stands_as};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;
#[cfg(verus_keep_ghost)]
use crate::told::rows::stands;
#[cfg(verus_keep_ghost)]
use crate::told::second;

verus! {

// ---- What is compared
/// Whether a key sorts a field as `by` says, over what the field holds.
pub(in crate::cql) open spec fn keyed(by: rows::By, way: Way, has: Value, x: Value) -> bool {
    &&& way.1 == !by.ascending
    &&& x == has
    &&& match way.2 {
        Compared::Texts => by.read == ReadAs::Text && plain(has),
        Compared::Mixed => by.read == ReadAs::Number && plain(has),
        Compared::AsTheyAre => by.read == ReadAs::Number && (numeral(has) || has is Missing),
    }
}

/// Whether a key sorts the time in milliseconds by the time itself.
pub(in crate::cql) open spec fn keyed_by_time(
    by: rows::By,
    way: Way,
    has: Value,
    x: Value,
) -> bool {
    &&& way.1 == !by.ascending
    &&& way.2 == Compared::AsTheyAre
    &&& by.read == ReadAs::Number
    &&& a_time(has)
    &&& x == millis(has)
}

/// What is asked where only the profile counts.
pub(in crate::cql) open spec fn profiled(e: Env) -> Asked {
    Asked { env: e, ..arbitrary() }
}

/// Where the rows without the field stand, for each key.
pub(in crate::cql) open spec fn missing_first(e: Env, ways: Seq<Way>) -> Seq<bool> {
    ways.map_values(
        |way: Way|
            if way.2 is Mixed {
                !second(e, "cql:sort_missing"@)
            } else {
                missing_at(e, way) is First
            },
    )
}

/// Where the values that are no numbers stand.
pub(in crate::cql) open spec fn texts_first(e: Env, ways: Seq<Way>) -> Seq<bool> {
    ways.map_values(|way: Way| !second(e, "cql:sort_text"@))
}

/// The order of `sort()` with these fields, the rows without one where the keys put
/// them, between events that have what it compares.
pub(in crate::cql) open spec fn page_order(by: Seq<rows::By>, ways: Seq<Way>) -> Before {
    |g: Ground, a: Event, b: Event|
        compared_by(by, a) && compared_by(by, b) ==> sorted_before(
            profiled(g.env),
            by,
            missing_first(g.env, ways),
            texts_first(g.env, ways),
            a,
            b,
        )
}

// ---- One field
/// How the keys of one field stand two values.
pub(in crate::cql) open spec fn coded(e: Env, way: Way, x: Value, y: Value) -> Order {
    stands(
        parts(e, way, false),
        as_keys(values_of(e, way, x)),
        as_keys(values_of(e, way, y)),
        parts(e, way, false).len(),
    )
}

/// How the page stands them.
pub(in crate::cql) open spec fn paged(e: Env, by: rows::By, way: Way, x: Value, y: Value) -> Order {
    stand(
        profiled(e),
        by.read,
        by.ascending,
        if way.2 is Mixed {
            !second(e, "cql:sort_missing"@)
        } else {
            missing_at(e, way) is First
        },
        !second(e, "cql:sort_text"@),
        x,
        y,
    )
}

/// A key has a value for each part.
pub(in crate::cql) proof fn lemma_one_length(e: Env, way: Way, x: Value)
    ensures
        values_of(e, way, x).len() == parts(e, way, false).len(),
{
}

/// A sort as text stands two values as the page does.
proof fn lemma_text_field(e: Env, by: rows::By, way: Way, x: Value, y: Value)
    requires
        way.2 == Compared::Texts,
        keyed(by, way, x, x),
        keyed(by, way, y, y),
    ensures
        coded(e, way, x, y) == paged(e, by, way, x, y),
{
    hide(keys);
    reveal_with_fuel(stands, 2);
    lemma_letters(e, x);
    lemma_letters(e, y);
}

/// The key of a value is the key of the text the page compares.
proof fn lemma_letters(e: Env, v: Value)
    requires
        plain(v),
    ensures
        v is Missing ==> in_letters(e, v) is Missing,
        !(v is Missing) ==> in_letters(e, v) == Value::Str(rows::folded(profiled(e), v)),
{
}

/// A column of numbers stands two values as the page does.
proof fn lemma_number_field(e: Env, by: rows::By, way: Way, x: Value, y: Value)
    requires
        way.2 == Compared::AsTheyAre,
        keyed(by, way, x, x),
        keyed(by, way, y, y),
    ensures
        coded(e, way, x, y) == paged(e, by, way, x, y),
{
    reveal_with_fuel(stands, 2);
}

/// The number that a key is made of is the number the page reads in a value.
pub(in crate::cql) proof fn lemma_numbers(v: Value)
    requires
        plain(v),
    ensures
        number_key(v) is Missing <==> number_of(v) is Missing,
        !(number_key(v) is Missing) ==> key(number_key(v)) == key(number_of(v)),
{
    lemma_two_to_positive(1074);
    match v {
        Value::Real(r) => {
            lemma_real_number(v, r);
        },
        Value::Str(s) => {
            match read_number(s) {
                Some(Value::Real(r)) => {
                    lemma_real_number(v, r);
                },
                _ => {},
            }
        },
        _ => {},
    }
}

/// The same of a value that reads as a double.
proof fn lemma_real_number(v: Value, r: u64)
    requires
        v == Value::Real(r) || (v matches Value::Str(s) && read_number(s) == Some(Value::Real(r))),
        two_to(1074) > 0,
    ensures
        !(number_key(v) is Missing),
        key(number_key(v)) == key(Value::Real(r)),
{
    let d = two_to(1074) as int;
    let n = scaled(r);
    if n % d == 0 && fits(n / d) {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n, d);
        assert((n / d) * d == n) by (nonlinear_arith)
            requires
                n == d * (n / d) + n % d,
                n % d == 0,
        ;
    }
}

pub(super) proof fn lemma_two_to_positive(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_two_to_positive((n - 1) as nat);
    }
}

/// How one part of an order stands two values.
spec fn here(part: (Dir, Place), a: Key, b: Key) -> Order {
    stands(seq![part], seq![a], seq![b], 1)
}

/// Three parts decide one after the other.
proof fn lemma_three(by: Seq<(Dir, Place)>, a: Seq<Key>, b: Seq<Key>)
    requires
        by.len() == 3,
        a.len() == 3,
        b.len() == 3,
    ensures
        stands(by, a, b, 3) == then(
            then(here(by[0], a[0], b[0]), here(by[1], a[1], b[1])),
            here(by[2], a[2], b[2]),
        ),
{
    hide(keys);
    reveal_with_fuel(stands, 4);
}

/// The first part of a mixed field stands rows by whether they have it.
proof fn lemma_there_part(place: Place, x: Value, y: Value)
    ensures
        here((Dir::Asc, place), key(there_key(x)), key(there_key(y)))
            == opentide_semantics::value::numbers(
            if x is Missing {
                if place is First {
                    0
                } else {
                    3
                }
            } else {
                1
            },
            if y is Missing {
                if place is First {
                    0
                } else {
                    3
                }
            } else {
                1
            },
        ),
{
    reveal_with_fuel(stands, 2);
}

/// What the first key of a mixed field is over a value.
spec fn there_key(v: Value) -> Value {
    if v is Missing {
        Value::Missing
    } else {
        Value::Int(1)
    }
}

/// A field of numbers and texts stands two values as the page does.
proof fn lemma_mixed_field(e: Env, by: rows::By, way: Way, x: Value, y: Value)
    requires
        way.2 == Compared::Mixed,
        keyed(by, way, x, x),
        keyed(by, way, y, y),
    ensures
        coded(e, way, x, y) == paged(e, by, way, x, y),
{
    hide(keys);
    hide(number_key);
    hide(tie);
    hide(in_letters);
    let (p, l, r) = (
        parts(e, way, false),
        as_keys(values_of(e, way, x)),
        as_keys(values_of(e, way, y)),
    );
    assert(values_of(e, way, x) =~= seq![there_key(x), number_key(x), tie(e, x)]);
    assert(values_of(e, way, y) =~= seq![there_key(y), number_key(y), tie(e, y)]);
    lemma_three(p, l, r);
    lemma_numbers(x);
    lemma_numbers(y);
    lemma_there_part(p[0].1, x, y);
    lemma_mixed_rest(e, by, way, x, y);
}

/// The second and third parts, over what the first leaves.
proof fn lemma_mixed_rest(e: Env, by: rows::By, way: Way, x: Value, y: Value)
    requires
        way.2 == Compared::Mixed,
        keyed(by, way, x, x),
        keyed(by, way, y, y),
        number_key(x) is Missing <==> number_of(x) is Missing,
        number_key(y) is Missing <==> number_of(y) is Missing,
        !(number_key(x) is Missing) ==> key(number_key(x)) == key(number_of(x)),
        !(number_key(y) is Missing) ==> key(number_key(y)) == key(number_of(y)),
    ensures
        ({
            let p = parts(e, way, false);
            let first = opentide_semantics::value::numbers(
                if x is Missing {
                    if p[0].1 is First {
                        0
                    } else {
                        3
                    }
                } else {
                    1
                },
                if y is Missing {
                    if p[0].1 is First {
                        0
                    } else {
                        3
                    }
                } else {
                    1
                },
            );
            then(
                then(first, here(p[1], key(number_key(x)), key(number_key(y)))),
                here(p[2], key(tie(e, x)), key(tie(e, y))),
            ) == paged(e, by, way, x, y)
        }),
{
    reveal_with_fuel(stands, 2);
    lemma_letters(e, x);
    lemma_letters(e, y);
    if x is Missing {
        lemma_missing_number(e, x);
    }
    if y is Missing {
        lemma_missing_number(e, y);
    }
}

/// Nothing has no number and no text.
proof fn lemma_missing_number(e: Env, v: Value)
    requires
        v is Missing,
    ensures
        number_key(v) is Missing,
        tie(e, v) is Missing,
{
}

/// The keys of one field stand two values as the page does.
pub(in crate::cql) proof fn lemma_one_field(e: Env, by: rows::By, way: Way, x: Value, y: Value)
    requires
        keyed(by, way, x, x),
        keyed(by, way, y, y),
    ensures
        coded(e, way, x, y) == paged(e, by, way, x, y),
{
    match way.2 {
        Compared::Texts => lemma_text_field(e, by, way, x, y),
        Compared::Mixed => lemma_mixed_field(e, by, way, x, y),
        Compared::AsTheyAre => lemma_number_field(e, by, way, x, y),
    }
}

/// The milliseconds of a time are a number, and of no time nothing.
pub(in crate::cql) proof fn lemma_millis(time: Value)
    requires
        a_time(time),
    ensures
        millis(time) is Missing <==> time is Missing,
        numeral(millis(time)) || millis(time) is Missing,
{
    lemma_two_to_positive(1074);
    if time is Missing {
        assert(millis(time) == Value::Missing);
    } else {
        let m = time->Time_0;
        assert(time == Value::Time(m));
        assert(millis(time) == Value::Int(m / 1_000_000));
    }
}

/// A row without the time stands where the key puts a missing value, whatever the other row
/// holds: the time itself and its milliseconds stand the two rows the same way.
#[verifier::spinoff_prover]
proof fn lemma_time_missing(e: Env, by: rows::By, way: Way, s: Value, t: Value, x: Value, y: Value)
    requires
        keyed_by_time(by, way, s, x),
        keyed_by_time(by, way, t, y),
        s is Missing || t is Missing,
    ensures
        coded(e, way, s, t) == paged(e, by, way, x, y),
{
    hide(paged);
    hide(coded);
    hide(millis);
    hide(keys);
    lemma_millis(s);
    lemma_millis(t);
    assert(keyed(by, way, x, x));
    assert(keyed(by, way, y, y));
    lemma_one_field(e, by, way, x, y);
    assert(coded(e, way, s, t) == coded(e, way, x, y)) by {
        reveal(coded);
        reveal_with_fuel(stands, 2);
        assert(parts(e, way, false).len() == 1);
        assert(values_of(e, way, s) =~= seq![s]);
        assert(values_of(e, way, t) =~= seq![t]);
        assert(values_of(e, way, x) =~= seq![x]);
        assert(values_of(e, way, y) =~= seq![y]);
        assert(as_keys(seq![s])[0] == key(s) && as_keys(seq![t])[0] == key(t));
        assert(as_keys(seq![x])[0] == key(x) && as_keys(seq![y])[0] == key(y));
        assert(key(s) is Missing <==> s is Missing);
        assert(key(t) is Missing <==> t is Missing);
        assert(key(x) is Missing <==> x is Missing);
        assert(key(y) is Missing <==> y is Missing);
    }
}

/// The same of two rows that have their time.
#[verifier::spinoff_prover]
proof fn lemma_time_present(e: Env, by: rows::By, way: Way, s: Value, t: Value, x: Value, y: Value)
    requires
        keyed_by_time(by, way, s, x),
        keyed_by_time(by, way, t, y),
        !(s is Missing),
        !(t is Missing),
    ensures
        !(coded(e, way, s, t) is After) ==> !(paged(e, by, way, x, y) is After),
{
    if s is Missing || t is Missing {
        lemma_time_missing(e, by, way, s, t, x, y);
        return;
    }
    reveal_with_fuel(stands, 2);
    lemma_two_to_positive(1074);
    let (m, n) = (s->Time_0, t->Time_0);
    let (p, q) = (m / 1_000_000, n / 1_000_000);
    let unit = two_to(1074) as int;
    assert(x == Value::Int(p));
    assert(y == Value::Int(q));
    if m <= n {
        vstd::arithmetic::div_mod::lemma_div_is_ordered(m, n, 1_000_000);
        vstd::arithmetic::mul::lemma_mul_inequality(p, q, unit);
    }
    if n <= m {
        vstd::arithmetic::div_mod::lemma_div_is_ordered(n, m, 1_000_000);
        vstd::arithmetic::mul::lemma_mul_inequality(q, p, unit);
    }
}

/// The time itself puts no event behind one that the milliseconds put behind it.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_time_field(
    e: Env,
    by: rows::By,
    way: Way,
    s: Value,
    t: Value,
    x: Value,
    y: Value,
)
    requires
        keyed_by_time(by, way, s, x),
        keyed_by_time(by, way, t, y),
    ensures
        !(coded(e, way, s, t) is After) ==> !(paged(e, by, way, x, y) is After),
{
    hide(millis);
    hide(paged);
    hide(coded);
    if s is Missing || t is Missing {
        lemma_time_missing(e, by, way, s, t, x, y);
    } else {
        lemma_time_present(e, by, way, s, t, x, y);
    }
}

} // verus!
