//! The three functions of CQL that are formulas: `geography:distance`,
//! `geohash` and `shannonEntropy`.
//!
//! What is trusted: that each term is worth the formula that the meaning names
//! (`distance_of`, `geohash_of`, `entropy_of`) without saying what it gives. A
//! module has no function for any of them, so the term computes it from the
//! core ones; the cases of `tests/cases/cql.json` with the pages' examples run
//! each. The tests of the degrees and of the text around these terms are not
//! proved.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

use opentide_core::ByteSpan;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Op, Predicate, Term};
use crate::placed::{put, term};
use crate::session::Session;
#[cfg(verus_keep_ghost)]
use crate::told::worth;
use crate::words::{Case, Truth};

#[cfg(verus_keep_ghost)]
use super::super::super::meaning::numbers::{
    distance_of, double, entropy_of, geohash_of, is_ascii, within,
};

/// The radius of the sphere, which gives the distance of the page's example, to
/// the last digit.
const EARTH: f64 = 6_371_009.0;
/// The letters of a geohash, five bits each.
const GEOHASH: &str = "0123456789bcdefghjkmnpqrstuvwxyz";
/// The cells that 30 bits of a coordinate number.
const CELLS: i64 = 1 << 30;

fn call(s: &Session<'_>, function: &str, args: Vec<Term>, at: ByteSpan) -> Term {
    term(s, Term::call(function, args), at)
}

fn two(s: &Session<'_>, function: &str, a: Term, b: Term, at: ByteSpan) -> Term {
    call(s, function, vec![a, b], at)
}

fn whole(s: &Session<'_>, n: i64, at: ByteSpan) -> Term {
    term(s, Term::constant(Constant::Int(n)), at)
}

fn real(s: &Session<'_>, n: f64, at: ByteSpan) -> Term {
    term(s, Term::constant(Constant::Real(n)), at)
}

fn holds(s: &Session<'_>, a: Term, op: Op, b: Term, at: ByteSpan) -> Predicate {
    put(s, Predicate::test(a, op, vec![b], Truth::False), at)
}

verus! {

/// The metres between two places, by the haversine formula, of degrees cast to
/// doubles: latitude and longitude of the first, then of the second.
///
/// Trusted: the term computes `distance_of`.
#[verifier::external_body]
pub(in crate::cql) fn distance(
    s: &Session<'_>,
    [lat1, lon1, lat2, lon2]: [Term; 4],
    at: ByteSpan,
) -> (r: Term)
    ensures
        forall|w: World, here: Scope, a: Value, b: Value, c: Value, d: Value|
            #![trigger worth(w, lat1, here, double(a)), worth(w, lon1, here, double(b)), worth(w, lat2, here, double(c)), worth(w, lon2, here, double(d))]
            worth(w, lat1, here, double(a)) && worth(w, lon1, here, double(b)) && worth(
                w,
                lat2,
                here,
                double(c),
            ) && worth(w, lon2, here, double(d)) && (number(a) matches Some(a) && within(a, 90))
                && (number(b) matches Some(b) && within(b, 180)) && (number(c) matches Some(c)
                && within(c, 90)) && (number(d) matches Some(d) && within(d, 180)) ==> worth(
                w,
                r,
                here,
                Value::Real(distance_of(number(a)->0, number(b)->0, number(c)->0, number(d)->0)),
            ),
{
    let radians = |of: Term|
        {
            let turn = real(s, std::f64::consts::PI / 180.0, at);
            two(s, "multiply", of, turn, at)
        };
    let (lat1, lat2) = (radians(lat1), radians(lat2));
    let (lon1, lon2) = (radians(lon1), radians(lon2));
    let one = |function: &str, a: Term| call(s, function, vec![a], at);
    // The square of the sine of half of what is between two angles.
    let half = |from: Term, to: Term|
        {
            let between = two(s, "subtract", to, from, at);
            let sine = one("sin", two(s, "multiply", between, real(s, 0.5, at), at));
            two(s, "multiply", sine.again(), sine, at)
        };
    let cosines = two(s, "multiply", one("cos", lat1.again()), one("cos", lat2.again()), at);
    let along = two(s, "multiply", cosines, half(lon1, lon2), at);
    let chord = two(s, "add", half(lat1, lat2), along, at);
    let chord = two(s, "least", chord, real(s, 1.0, at), at);
    let angle = one("asin", one("sqrt", chord));
    let angle = two(s, "multiply", real(s, 2.0, at), angle, at);
    two(s, "multiply", real(s, EARTH, at), angle, at)
}

/// The geohash of so many letters, of degrees cast to doubles: the bits of the
/// cell that the coordinates are in, those of longitude and latitude in turn,
/// five to a letter.
///
/// Trusted: the term computes `geohash_of`.
#[verifier::external_body]
pub(in crate::cql) fn geohash(
    s: &Session<'_>,
    lat: &Term,
    lon: &Term,
    letters: i64,
    at: ByteSpan,
) -> (r: Term)
    requires
        1 <= letters <= 12,
    ensures
        forall|w: World, here: Scope, a: Value, b: Value|
            #![trigger worth(w, *lat, here, double(a)), worth(w, *lon, here, double(b))]
            worth(w, *lat, here, double(a)) && worth(w, *lon, here, double(b)) && (number(
                a,
            ) matches Some(a) && within(a, 90)) && (number(b) matches Some(b) && within(b, 180))
                ==> worth(
                w,
                r,
                here,
                Value::Str(geohash_of(number(a)->0, number(b)->0, letters as nat)),
            ),
{
    // Which of 2^30 cells a coordinate is in, as halving the range again and
    // again finds it. A cell's edges are exact numbers, so the value of the
    // division is put right against them.
    let cell_of = |value: &Term, far: f64|
        {
            let width = far * 2.0 / f64::from(1_u32 << 30);
            let from = two(s, "add", value.again(), real(s, far, at), at);
            let ratio = Term::call("divide", vec![from, real(s, width, at)]).with("result", "real");
            let down = call(s, "floor", vec![term(s, ratio, at)], at);
            let guess = term(s, Term::call("cast", vec![down]).with("to", "int"), at);
            let edge = |cell: Term|
                {
                    let along = two(s, "multiply", cell, real(s, width, at), at);
                    two(s, "add", real(s, -far, at), along, at)
                };
            let next = two(s, "add", guess.again(), whole(s, 1, at), at);
            let before = two(s, "subtract", guess.again(), whole(s, 1, at), at);
            let cases =
                vec![
            (
                holds(s, value.again(), Op::Lt, edge(guess.again()), at),
                before,
            ),
            (holds(s, value.again(), Op::Ge, edge(next.again()), at), next),
        ];
            let found = term(s, Term::choose(cases, Some(guess)), at);
            two(s, "least", found, whole(s, CELLS - 1, at), at)
        };
    let (north, east) = (cell_of(lat, 90.0), cell_of(lon, 180.0));
    // Two letters at a time take five bits of each.
    let element = "$five";
    let five = |cells: &Term|
        {
            let width = term(s, Term::element(element), at);
            let shifted = Term::call("divide", vec![cells.again(), width]).with("result", "floor");
            two(s, "bit_and", term(s, shifted, at), whole(s, 31, at), at)
        };
    let letter = |east_bits: [i64; 5], north_bits: [i64; 5]|
        {
            let table = |weights: [i64; 5], cells: &Term|
                {
                    let all = (0..32_i64).map(
                        |n|
                            {
                                let sum = (0..5).filter(|bit| n & (1 << bit) != 0).map(
                                    |bit| weights[bit],
                                ).sum();
                                whole(s, sum, at)
                            },
                    ).collect();
                    let all = call(s, "list", all, at);
                    two(s, "get", all, five(cells), at)
                };
            let x = table(east_bits, &east);
            let y = table(north_bits, &north);
            let value = two(s, "add", x, y, at);
            let alphabet = term(s, Term::text(GEOHASH), at);
            let part = Term::call("substring", vec![alphabet, value, whole(s, 1, at)]);
            term(s, part.with("unit", "char"), at)
        };
    // The weights are by the place of a bit among the five, from the last. Ten
    // bits, from the first: longitude 4, latitude 4, longitude 3, latitude 3,
    // longitude 2 are the first letter; latitude 2, longitude 1, latitude 1,
    // longitude 0, latitude 0 the second.
    let first = letter([0, 0, 1, 4, 16], [0, 0, 0, 2, 8]);
    let second = letter([2, 8, 0, 0, 0], [1, 4, 16, 0, 0]);
    let pair = call(s, "concat", vec![first, second], at);
    let shifts = (0..6).map(|i| whole(s, 1 << (25 - 5 * i), at)).collect();
    let shifts = call(s, "list", shifts, at);
    let pairs = Term::call("list_map", vec![shifts]).with("as", element).with("do", pair);
    let pairs = term(s, pairs, at);
    let nothing = term(s, Term::text(""), at);
    let all = two(s, "join", pairs, nothing, at);
    let start = whole(s, 0, at);
    let count = whole(s, letters, at);
    let hash = Term::call("substring", vec![all, start, count]).with("unit", "char");
    term(s, hash, at)
}

/// The Shannon entropy of a text: the sum, over its different characters, of
/// `p * log2(1 / p)`, where `p` is the share of the text that one is. `one` and
/// `other` name the characters that the two walks are at.
///
/// Trusted: of a text of ASCII characters that is not empty, the term computes
/// `entropy_of`.
#[verifier::external_body]
pub(in crate::cql) fn entropy(
    s: &Session<'_>,
    text: &Term,
    (one, other): (&str, &str),
    at: ByteSpan,
) -> (r: Term)
    ensures
        forall|w: World, here: Scope, t: Seq<char>|
            #![trigger worth(w, *text, here, Value::Str(t))]
            worth(w, *text, here, Value::Str(t)) && t.len() > 0 && is_ascii(t) ==> worth(
                w,
                r,
                here,
                Value::Real(entropy_of(t)),
            ),
{
    let characters = Term::call("capture", vec![text.again()]).with("pattern", "(?s).").with(
        "dialect",
        "java",
    ).with("group", 0_u32).with("case", "exact").with("all", true);
    let characters = term(s, characters, at);
    let element = |name: &str| term(s, Term::element(name), at);
    let same = Predicate::test(
        element(other),
        Op::Eq(Some(Case::Exact.into())),
        vec![element(one)],
        Truth::False,
    );
    let same = put(s, same, at);
    let these = Term::call("list_filter", vec![characters.again()]).with("as", other).with(
        "where",
        same,
    );
    let count = call(s, "size", vec![term(s, these, at)], at);
    let all = call(s, "size", vec![characters.again()], at);
    let share = Term::call("divide", vec![count.again(), all.again()]).with("result", "real");
    let inverse = Term::call("divide", vec![all, count]).with("result", "real");
    let bits = Term::call("log", vec![term(s, inverse, at)]).with("base", 2_u32);
    let part = Term::call("multiply", vec![term(s, share, at), term(s, bits, at)]);
    let distinct = call(s, "list_distinct", vec![characters], at);
    let parts = Term::call("list_map", vec![distinct]).with("as", one).with(
        "do",
        term(s, part, at),
    );
    let sum = term(s, parts, at);
    call(s, "list_sum", vec![sum], at)
}

} // verus!
