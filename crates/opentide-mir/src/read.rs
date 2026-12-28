//! The JSON a text writes, read as `opentide_semantics::grammar` defines it.
//!
//! A text is read from left to right, once. The functions that read a value
//! call each other once for each level it nests, and never past [`DEEPEST`].

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::form::{deepest, depth, width};
#[cfg(verus_keep_ghost)]
use opentide_semantics::grammar::{
    self, escape, exponent, four, hex_value, number, read_json, starts, string_rest, unspaced,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::is_finite;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, fits, leading, read_real};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::two_to;

use crate::json::{Json, Kind};
#[cfg(verus_keep_ghost)]
use crate::json::{json, jsons, lemma_json, members, signed, sized, within};

/// The most levels of values a module may nest, the innermost value counted: a
/// number in 63 lists is read, and one in 64 is not. Reading, checking
/// and dropping one recurse once or more per level, and the deepest must fit
/// a stack of 1 MiB, the smallest a host gives, or of 4 MiB in an unoptimised
/// build, whose frames are larger (`tests/deep.rs`).
#[verus_verify]
pub const DEEPEST: usize = 64;

/// Why a text has no value to read.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Why {
    /// It is no JSON.
    NoJson,
    /// It nests deeper than [`DEEPEST`]. It is not read further, so it may be
    /// no JSON either.
    TooDeep,
    /// It holds a number that is too large for every double.
    TooLarge,
}

/// Where a text has no value to read, and why.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Misread {
    /// The number of the character.
    pub at: usize,
    /// What is wrong there.
    pub why: Why,
}

/// A text that is no JSON, from this character on.
#[verus_spec(r =>
    ensures
        r.at == at,
        r.why is NoJson,
)]
fn no_json(at: usize) -> Misread {
    Misread {
        at,
        why: Why::NoJson,
    }
}

/// The first character at or after `at` that is not white space.
#[verus_spec(r =>
    requires
        at <= s@.len(),
    ensures
        at <= r <= s@.len() <= usize::MAX,
        unspaced(s@.skip(at as int)) == s@.skip(r as int),
)]
fn space(s: &[char], at: usize) -> usize {
    let many = s.len();
    let mut i = at;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            many == s@.len(),
            at <= i <= s@.len() <= usize::MAX,
            unspaced(s@.skip(at as int)) == unspaced(s@.skip(i as int)),
        decreases s@.len() - i,
    ))]
    while i < many && matches!(s[i], ' ' | '\t' | '\n' | '\r') {
        proof! { assert(s@.skip(i as int).skip(1) =~= s@.skip(i as int + 1)); }
        i += 1;
    }
    i
}

/// Whether the character at a place is this one.
#[verus_spec(r =>
    requires
        at <= s@.len(),
    ensures
        r == starts(s@.skip(at as int), seq![c]),
        r ==> at < s@.len() && s@[at as int] == c,
        r <==> at < s@.len() && s@[at as int] == c,
)]
pub(crate) fn is(s: &[char], at: usize, c: char) -> bool {
    proof! {
        let rest = s@.skip(at as int);
        if rest.len() > 0 {
            assert(rest.take(1) =~= seq![rest[0]]);
            assert(seq![c][0] == c);
        }
    }
    at < s.len() && s[at] == c
}

/// The number of a hexadecimal digit.
#[verus_spec(r =>
    ensures
        r is Some <==> hex_value(c) is Some,
        r matches Some(n) ==> n < 16 && Some(n as nat) == hex_value(c),
)]
pub(crate) fn hex(c: char) -> Option<u32> {
    match c {
        '0'..='9' => Some(c as u32 - 48),
        'a'..='f' => Some(c as u32 - 87),
        'A'..='F' => Some(c as u32 - 55),
        _ => None,
    }
}

/// The number that four hexadecimal digits write.
#[verus_spec(r =>
    requires
        at <= s@.len(),
    ensures
        r is Some <==> four(s@.skip(at as int)) is Some,
        r matches Some(n) ==> n < 0x1_0000 && at + 4 <= s@.len() && Some(n as nat) == four(s@.skip(at as int)),
)]
fn code(s: &[char], at: usize) -> Option<u32> {
    if s.len() - at < 4 {
        return None;
    }
    match (hex(s[at]), hex(s[at + 1]), hex(s[at + 2]), hex(s[at + 3])) {
        (Some(first), Some(second), Some(third), Some(last)) => {
            Some(4096 * first + 256 * second + 16 * third + last)
        }
        _ => None,
    }
}

/// The character that a `\u` and its digits write, two of them past `U+FFFF`,
/// and where it ends; `at` is at the `u`.
#[verus_spec(r =>
    requires
        at < s@.len(),
        s@[at as int] == 'u',
    ensures
        r is Some <==> escape(s@.skip(at as int)) is Some,
        r matches Some((c, end)) ==> at < end <= s@.len()
            && escape(s@.skip(at as int)) == Some((c, (end - at) as nat)),
)]
fn by_number(s: &[char], at: usize) -> Option<(char, usize)> {
    proof! {
        let rest = s@.skip(at as int);
        assert(rest.skip(1) =~= s@.skip(at as int + 1));
        if at + 5 <= s@.len() {
            assert(rest.skip(5) =~= s@.skip(at as int + 5));
        }
        if at + 7 <= s@.len() {
            assert(rest.skip(7) =~= s@.skip(at as int + 7));
            let two = rest.skip(5).take(2);
            assert(two =~= seq![s@[at as int + 5], s@[at as int + 6]]);
            assert(two[0] == s@[at as int + 5] && two[1] == s@[at as int + 6]);
            assert(seq!['\\', 'u'][0] == '\\' && seq!['\\', 'u'][1] == 'u');
        }
    }
    let room = s.len() - at;
    let high = code(s, at + 1)?;
    if !(0xd800..0xe000).contains(&high) {
        return Some((char::from_u32(high)?, at + 5));
    }
    if high >= 0xdc00 || room < 7 || s[at + 5] != '\\' || s[at + 6] != 'u' {
        return None;
    }
    let low = code(s, at + 7)?;
    if !(0xdc00..0xe000).contains(&low) {
        return None;
    }
    let both = 0x1_0000 + 0x400 * (high - 0xd800) + (low - 0xdc00);
    Some((char::from_u32(both)?, at + 11))
}

/// The character an escape writes, and where it ends; `at` is after the `\`.
#[verus_spec(r =>
    requires
        at <= s@.len(),
    ensures
        r is Some <==> escape(s@.skip(at as int)) is Some,
        r matches Some((c, end)) ==> at < end <= s@.len()
            && escape(s@.skip(at as int)) == Some((c, (end - at) as nat)),
)]
fn escaped(s: &[char], at: usize) -> Option<(char, usize)> {
    if at == s.len() {
        return None;
    }
    let simple = match s[at] {
        '"' => '"',
        '\\' => '\\',
        '/' => '/',
        'b' => '\u{8}',
        'f' => '\u{c}',
        'n' => '\n',
        'r' => '\r',
        't' => '\t',
        'u' => return by_number(s, at),
        _ => return None,
    };
    Some((simple, at + 1))
}

verus! {

/// What was read before, and what is read after it.
spec fn after<T>(before: Seq<T>, rest: grammar::Read<Seq<T>>) -> grammar::Read<Seq<T>> {
    match rest {
        Some((more, rest)) => Some((before + more, rest)),
        None => None,
    }
}

/// The first values of a value are within a depth exactly when each is.
pub(crate) proof fn lemma_deepest(j: formal::Json, n: nat, deep: nat)
    requires
        n <= width(j),
    ensures
        j matches formal::Json::List(of) ==> (deepest(j, n) <= deep <==> forall|i: int|
            0 <= i < n ==> depth(#[trigger] of[i]) <= deep),
        j matches formal::Json::Object(of) ==> (deepest(j, n) <= deep <==> forall|i: int|
            0 <= i < n ==> depth((#[trigger] of[i]).1) <= deep),
        depth(j) == 1 + deepest(j, width(j)),
        n == 0 ==> deepest(j, n) == 0,
    decreases n,
{
    reveal_with_fuel(depth, 2);
    reveal_with_fuel(deepest, 3);
    if n > 0 {
        lemma_deepest(j, (n - 1) as nat, deep);
    }
}

/// A value that holds no other nests one level, and none nests less.
proof fn lemma_leaf()
    ensures
        forall|j: formal::Json| #[trigger] depth(j) >= 1 && (width(j) == 0 ==> depth(j) == 1),
{
    assert forall|j: formal::Json| #[trigger]
        depth(j) >= 1 && (width(j) == 0 ==> depth(j) == 1) by {
        lemma_deepest(j, 0, 0);
    }
}

/// One character of a string, and how long what writes it is.
proof fn lemma_character(s: Seq<char>, c: char, long: int)
    requires
        s.len() > 0,
        s[0] != '"',
        s[0] as u32 >= 0x20,
        0 < long <= s.len(),
        s[0] == '\\' ==> escape(s.skip(1)) == Some((c, (long - 1) as nat)),
        s[0] != '\\' ==> c == s[0] && long == 1,
    ensures
        string_rest(s) == after(seq![c], string_rest(s.skip(long))),
{
}

/// What stands before what is read after it, in two parts.
proof fn lemma_after<T>(a: Seq<T>, b: Seq<T>, rest: grammar::Read<Seq<T>>)
    ensures
        after(a, after(b, rest)) == after(a + b, rest),
        after(Seq::empty(), rest) == rest,
{
    if let Some((more, _)) = rest {
        assert(a + (b + more) =~= (a + b) + more);
        assert(Seq::<T>::empty() + more =~= more);
    }
}

/// The number at the start of a text, for proofs that need no more of it than
/// what the lemmas below say.
#[verifier::opaque]
spec fn numbered(s: Seq<char>) -> grammar::Read<formal::Json> {
    number(s)
}

/// No number: no digits, or a 0 with more after it.
proof fn lemma_no_number(s: Seq<char>, sign: int)
    requires
        sign == if s.len() > 0 && s[0] == '-' {
            1int
        } else {
            0
        },
        leading(s.skip(sign)) == 0 || (leading(s.skip(sign)) > 1 && s[sign] == '0'),
    ensures
        numbered(s) is None,
{
    reveal(numbered);
}

/// The parts of a number, each found by itself.
proof fn lemma_number(s: Seq<char>, sign: int, point: int, after: int, long: int)
    requires
        sign == if s.len() > 0 && s[0] == '-' {
            1int
        } else {
            0
        },
        sign <= point <= after <= long <= s.len(),
        point - sign == leading(s.skip(sign)),
        point > sign,
        point - sign > 1 ==> s[sign] != '0',
        after == if point < s.len() && s[point] == '.' && leading(s.skip(point + 1)) > 0 {
            point + 1 + leading(s.skip(point + 1))
        } else {
            point
        },
        long - after == exponent(s.skip(after)),
    ensures
        numbered(s) == if long == point {
            Some(
                (
                    formal::Json::Int(signed(sign == 1, digits_value(s.subrange(sign, point)))),
                    s.skip(long),
                ),
            )
        } else if is_finite(read_real(s.take(long))) {
            Some((formal::Json::Real(read_real(s.take(long))), s.skip(long)))
        } else {
            None
        },
{
    reveal(numbered);
}

/// The value at the start of a text, its other values, and its members, for
/// proofs that need no more of them than what the lemmas below say.
#[verifier::opaque]
spec fn valued(s: Seq<char>) -> grammar::Read<formal::Json> {
    grammar::value(s)
}

/// One or more values, and the `]`.
#[verifier::opaque]
spec fn itemed(s: Seq<char>) -> grammar::Read<Seq<formal::Json>> {
    grammar::items(s)
}

/// One or more members, and the `}`.
#[verifier::opaque]
spec fn membered(s: Seq<char>) -> grammar::Read<Seq<(Seq<char>, formal::Json)>> {
    grammar::members(s)
}

/// What reading a value within a depth gives: the value that `whole` says,
/// each of its places in the text, and where it ends; or a place where
/// something is wrong, and then there is no value, or it nests too deep where
/// that is said.
spec fn gives(
    whole: grammar::Read<formal::Json>,
    s: Seq<char>,
    from: int,
    deep: nat,
    r: Result<(Json, usize), Misread>,
) -> bool {
    match r {
        Ok((j, end)) => {
            &&& from < end <= s.len()
            &&& whole == Some((json(j), s.skip(end as int)))
            &&& sized(j)
            &&& within(j, s.len())
            &&& depth(json(j)) <= deep
        },
        Err(wrong) => {
            &&& wrong.at <= s.len()
            &&& whole matches Some((j, _)) ==> wrong.why is TooDeep && depth(j) > deep
        },
    }
}

/// What is left after some characters more.
proof fn lemma_on(s: Seq<char>, at: int, n: int)
    ensures
        0 <= at && 0 <= n && at + n <= s.len() ==> s.skip(at).skip(n) == s.skip(at + n),
{
    if 0 <= at && 0 <= n && at + n <= s.len() {
        assert(s.skip(at).skip(n) =~= s.skip(at + n));
    }
}

/// A value that is no string, list or object is one of three words or a
/// number.
#[verifier::spinoff_prover]
proof fn lemma_simple(s: Seq<char>)
    requires
        s.len() > 0,
        unspaced(s) == s,
        s[0] != '"' && s[0] != '[' && s[0] != '{',
    ensures
        valued(s) == if starts(s, seq!['n', 'u', 'l', 'l']) {
            Some((formal::Json::Null, s.skip(4)))
        } else if starts(s, seq!['t', 'r', 'u', 'e']) {
            Some((formal::Json::Bool(true), s.skip(4)))
        } else if starts(s, seq!['f', 'a', 'l', 's', 'e']) {
            Some((formal::Json::Bool(false), s.skip(5)))
        } else {
            number(s)
        },
{
    hide(number);
    hide(unspaced);
    hide(grammar::items);
    hide(grammar::members);
    reveal(valued);
    reveal_strlit("null");
    reveal_strlit("true");
    reveal_strlit("false");
    assert("null"@ =~= seq!['n', 'u', 'l', 'l']);
    assert("true"@ =~= seq!['t', 'r', 'u', 'e']);
    assert("false"@ =~= seq!['f', 'a', 'l', 's', 'e']);
}

/// White space before a value is nothing to it.
proof fn lemma_spaced(s: Seq<char>)
    ensures
        unspaced(unspaced(s)) == unspaced(s),
        valued(unspaced(s)) == valued(s),
    decreases s.len(),
{
    reveal(valued);
    if s.len() > 0 && (s[0] == ' ' || s[0] == '\t' || s[0] == '\n' || s[0] == '\r') {
        lemma_spaced(s.skip(1));
    }
}

/// A text from a place, and from a later one.
proof fn lemma_skip(s: Seq<char>, from: int, more: int)
    requires
        0 <= from,
        0 <= more,
        from + more <= s.len(),
    ensures
        s.skip(from).skip(more) == s.skip(from + more),
{
    assert(s.skip(from).skip(more) =~= s.skip(from + more));
}

/// The last value of a list, and one that has others after it.
proof fn lemma_items(s: Seq<char>, first: formal::Json, rest: Seq<char>)
    requires
        valued(s) == Some((first, rest)),
        unspaced(rest).len() <= s.len(),
    ensures
        starts(unspaced(rest), seq![']']) ==> itemed(s) == Some(
            (seq![first], unspaced(rest).skip(1)),
        ),
        !starts(unspaced(rest), seq![']']) && starts(unspaced(rest), seq![',']) ==> itemed(s)
            == after(seq![first], itemed(unspaced(rest).skip(1))),
        !starts(unspaced(rest), seq![']']) && !starts(unspaced(rest), seq![',']) ==> itemed(
            s,
        ) is None,
{
    reveal(valued);
    reveal(itemed);
}

/// The last member of an object, and one that has others after it.
proof fn lemma_members(
    s: Seq<char>,
    name: Seq<char>,
    colon: Seq<char>,
    first: formal::Json,
    rest: Seq<char>,
)
    requires
        starts(unspaced(s), seq!['"']),
        string_rest(unspaced(s).skip(1)) == Some((name, colon)),
        starts(unspaced(colon), seq![':']),
        unspaced(colon).len() <= s.len(),
        valued(unspaced(colon).skip(1)) == Some((first, rest)),
        unspaced(rest).len() <= s.len(),
    ensures
        starts(unspaced(rest), seq!['}']) ==> membered(s) == Some(
            (seq![(name, first)], unspaced(rest).skip(1)),
        ),
        !starts(unspaced(rest), seq!['}']) && starts(unspaced(rest), seq![',']) ==> membered(s)
            == after(seq![(name, first)], membered(unspaced(rest).skip(1))),
        !starts(unspaced(rest), seq!['}']) && !starts(unspaced(rest), seq![',']) ==> membered(
            s,
        ) is None,
{
    reveal(valued);
    reveal(membered);
}

/// The value of one member, read or not.
proof fn lemma_member(s: Seq<char>, name: Seq<char>, colon: Seq<char>)
    requires
        starts(unspaced(s), seq!['"']),
        string_rest(unspaced(s).skip(1)) == Some((name, colon)),
        starts(unspaced(colon), seq![':']),
        unspaced(colon).len() <= s.len(),
    ensures
        match (membered(s), valued(unspaced(colon).skip(1))) {
            (Some((all, _)), Some((first, _))) => all.len() > 0 && all[0].1 == first,
            (Some(_), None) => false,
            _ => true,
        },
{
    reveal(valued);
    reveal(membered);
}

/// A list with a value too deep in it, and one without.
proof fn lemma_list(s: Seq<char>, before: Seq<formal::Json>, here: Seq<char>, deep: nat)
    requires
        itemed(s) == after(before, itemed(here)),
        valued(here) matches Some((j, _)) ==> depth(j) > deep,
    ensures
        itemed(s) matches Some((all, _)) ==> depth(formal::Json::List(all)) > deep + 1,
        valued(here) is None ==> itemed(s) is None,
{
    reveal(valued);
    reveal(itemed);
    if let Some((all, _)) = itemed(s) {
        lemma_deepest(formal::Json::List(all), all.len(), deep);
        assert(depth(all[before.len() as int]) > deep);
    }
}

/// The same for an object.
proof fn lemma_object(
    s: Seq<char>,
    before: Seq<(Seq<char>, formal::Json)>,
    here: Seq<char>,
    deep: nat,
)
    requires
        membered(s) == after(before, membered(here)),
        membered(here) matches Some((all, _)) ==> all.len() > 0 && depth(all[0].1) > deep,
    ensures
        membered(s) matches Some((all, _)) ==> depth(formal::Json::Object(all)) > deep + 1,
        membered(here) is None ==> membered(s) is None,
{
    if let Some((all, _)) = membered(s) {
        lemma_deepest(formal::Json::Object(all), all.len(), deep);
        assert(depth(all[before.len() as int].1) > deep);
    }
}

/// A `[` and what follows it, and a `{`.
proof fn lemma_opened(s: Seq<char>, inner: Seq<char>)
    requires
        s.len() > 0,
        unspaced(s) == s,
        inner == unspaced(s.skip(1)),
        inner.len() < s.len(),
    ensures
        s[0] == '[' ==> valued(s) == if starts(inner, seq![']']) {
            Some((formal::Json::List(Seq::empty()), inner.skip(1)))
        } else {
            match itemed(inner) {
                Some((all, rest)) => Some((formal::Json::List(all), rest)),
                None => None,
            }
        },
        s[0] == '{' ==> valued(s) == if starts(inner, seq!['}']) {
            Some((formal::Json::Object(Seq::empty()), inner.skip(1)))
        } else {
            match membered(inner) {
                Some((all, rest)) => Some((formal::Json::Object(all), rest)),
                None => None,
            }
        },
{
    reveal(valued);
    reveal(itemed);
    reveal(membered);
}

} // verus!

/// The next character of a string, and where what writes it ends.
#[verus_spec(r =>
    requires
        at < s@.len(),
        s@[at as int] != '"',
    ensures
        match r {
            Some((c, end)) => at < end <= s@.len() && string_rest(s@.skip(at as int))
                == after(seq![c], string_rest(s@.skip(end as int))),
            None => string_rest(s@.skip(at as int)) is None,
        },
)]
fn character(s: &[char], at: usize) -> Option<(char, usize)> {
    proof! { assert(s@.skip(at as int).skip(1) =~= s@.skip(at as int + 1)); }
    if (s[at] as u32) < 0x20 {
        return None;
    }
    let (c, end) = if s[at] == '\\' {
        escaped(s, at + 1)?
    } else {
        (s[at], at + 1)
    };
    proof! {
        assert(s@.skip(at as int).skip(end - at) =~= s@.skip(end as int));
        lemma_character(s@.skip(at as int), c, end - at);
    }
    Some((c, end))
}

/// The rest of a string, and where it ends; `at` is after its first `"`.
#[verus_spec(r =>
    requires
        at <= s@.len(),
    ensures
        match r {
            Ok((text, end)) => at <= end <= s@.len()
                && string_rest(s@.skip(at as int)) == Some((text@, s@.skip(end as int))),
            Err(wrong) => wrong.at <= s@.len() && string_rest(s@.skip(at as int)) is None,
        },
)]
fn string(s: &[char], at: usize) -> Result<(String, usize), Misread> {
    let mut out = String::new();
    let mut i = at;
    proof! { lemma_after(Seq::empty(), Seq::empty(), string_rest(s@.skip(at as int))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= i <= s@.len(),
            string_rest(s@.skip(at as int)) == after(out@, string_rest(s@.skip(i as int))),
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        if s[i] == '"' {
            proof! {
                assert(s@.skip(i as int).skip(1) =~= s@.skip(i as int + 1));
                assert(out@ + Seq::<char>::empty() =~= out@);
            }
            return Ok((out, i + 1));
        }
        let Some((c, next)) = character(s, i) else {
            return Err(no_json(i));
        };
        proof! {
            lemma_after(out@, seq![c], string_rest(s@.skip(next as int)));
            assert(out@ + seq![c] =~= out@.push(c));
        }
        out.push(c);
        i = next;
    }
    Err(no_json(i))
}

/// Where the digits end that start at a place.
#[verus_spec(r =>
    requires
        at <= s@.len(),
    ensures
        at <= r <= s@.len(),
        leading(s@.skip(at as int)) == r - at,
        forall|i: int| at <= i < r ==> '0' <= #[trigger] s@[i] && s@[i] <= '9',
)]
pub fn digits(s: &[char], at: usize) -> usize {
    let mut i = at;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= i <= s@.len(),
            leading(s@.skip(at as int)) == i - at + leading(s@.skip(i as int)),
            forall|k: int| at <= k < i ==> '0' <= #[trigger] s@[k] && s@[k] <= '9',
        decreases s@.len() - i,
    ))]
    while i < s.len() && s[i].is_ascii_digit() {
        proof! { assert(s@.skip(i as int).skip(1) =~= s@.skip(i as int + 1)); }
        i += 1;
    }
    i
}

/// Where the exponent ends that starts at a place, which is that place for
/// none.
#[verus_spec(r =>
    requires
        at <= s@.len(),
    ensures
        at <= r <= s@.len(),
        exponent(s@.skip(at as int)) == r - at,
)]
fn power(s: &[char], at: usize) -> usize {
    if at == s.len() || !matches!(s[at], 'e' | 'E') {
        return at;
    }
    let from = if s.len() - at > 1 && matches!(s[at + 1], '+' | '-') {
        at + 2
    } else {
        at + 1
    };
    proof! { assert(s@.skip(at as int).skip(from - at) =~= s@.skip(from as int)); }
    let end = digits(s, from);
    if end > from { end } else { at }
}

/// Some characters as a text.
#[verus_spec(r =>
    requires
        from <= to <= s@.len(),
    ensures
        r@ == s@.subrange(from as int, to as int),
)]
pub fn part(s: &[char], from: usize, to: usize) -> String {
    let mut out = String::new();
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to <= s@.len(),
            out@ == s@.subrange(from as int, i as int),
        decreases to - i,
    ))]
    while i < to {
        out.push(s[i]);
        i += 1;
        proof! { assert(s@.subrange(from as int, i as int) =~= s@.subrange(from as int, i as int - 1).push(s@[i - 1])); }
    }
    out
}

/// The number that some digits write; `None` when 64 bits do not hold it.
#[verus_spec(r =>
    requires
        from <= to <= s@.len(),
        forall|i: int| from <= i < to ==> '0' <= #[trigger] s@[i] && s@[i] <= '9',
    ensures
        match r {
            Some(n) => digits_value(s@.subrange(from as int, to as int)) == n,
            None => digits_value(s@.subrange(from as int, to as int)) > u64::MAX,
        },
)]
pub fn whole(s: &[char], from: usize, to: usize) -> Option<u64> {
    let mut n: Option<u64> = Some(0);
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to <= s@.len(),
            forall|i: int| from <= i < to ==> '0' <= #[trigger] s@[i] && s@[i] <= '9',
            match n {
                Some(n) => digits_value(s@.subrange(from as int, i as int)) == n,
                None => digits_value(s@.subrange(from as int, i as int)) > u64::MAX,
            },
        decreases to - i,
    ))]
    while i < to {
        let digit = u64::from(s[i] as u32 - 48);
        n = match n {
            Some(n) => match n.checked_mul(10) {
                Some(n) => n.checked_add(digit),
                None => None,
            },
            None => None,
        };
        i += 1;
        proof! { assert(s@.subrange(from as int, i as int).drop_last() =~= s@.subrange(from as int, i as int - 1)); }
    }
    n
}

/// Where the fraction ends that starts at a place, which is that place for
/// none.
#[verus_spec(r =>
    requires
        at <= s@.len(),
    ensures
        at <= r <= s@.len(),
        r == if at < s@.len() && s@[at as int] == '.' && leading(s@.skip(at as int + 1)) > 0 {
            at + 1 + leading(s@.skip(at as int + 1))
        } else {
            at as int
        },
)]
fn fraction(s: &[char], at: usize) -> usize {
    if at < s.len() && s[at] == '.' {
        let end = digits(s, at + 1);
        if end > at + 1 {
            return end;
        }
    }
    at
}

/// Where the parts of the number at a place are: its digits, after a sign;
/// their end; and the end of it all, with a fraction and an exponent.
// rlimit(30): five texts cut from one, each a `skip` or `take` of another.
#[verus_verify(spinoff_prover, rlimit(30))]
#[verus_spec(r =>
    requires
        at <= s@.len(),
    ensures
        match r {
            Some((from, point, end)) => {
                &&& at <= from < point <= end <= s@.len()
                &&& forall|i: int| from <= i < point ==> '0' <= #[trigger] s@[i] && s@[i] <= '9'
                &&& numbered(s@.skip(at as int)) == if end == point {
                    Some((
                        formal::Json::Int(
                            signed(from != at, digits_value(s@.subrange(from as int, point as int))),
                        ),
                        s@.skip(end as int),
                    ))
                } else {
                    let bits = read_real(s@.subrange(at as int, end as int));
                    if is_finite(bits) {
                        Some((formal::Json::Real(bits), s@.skip(end as int)))
                    } else {
                        None
                    }
                }
            },
            None => numbered(s@.skip(at as int)) is None,
        },
)]
fn extent(s: &[char], at: usize) -> Option<(usize, usize, usize)> {
    let from = if at < s.len() && s[at] == '-' {
        at + 1
    } else {
        at
    };
    proof! { assert(s@.skip(at as int).skip(from - at) =~= s@.skip(from as int)); }
    let point = digits(s, from);
    if point == from || (point - from > 1 && s[from] == '0') {
        proof! { lemma_no_number(s@.skip(at as int), from - at); }
        return None;
    }
    let after = fraction(s, point);
    let end = power(s, after);
    proof! {
        let t = s@.skip(at as int);
        assert(t.skip(after - at) =~= s@.skip(after as int));
        assert(t.skip(end - at) =~= s@.skip(end as int));
        assert(t.take(end - at) =~= s@.subrange(at as int, end as int));
        assert(t.subrange(from - at, point - at) =~= s@.subrange(from as int, point as int));
        if point < s@.len() {
            assert(t.skip(point - at + 1) =~= s@.skip(point as int + 1));
        }
        lemma_number(t, from - at, point - at, after - at, end - at);
    }
    Some((from, point, end))
}

/// The whole number that some digits write, with its sign.
#[verus_spec(r =>
    requires
        from <= to <= s@.len(),
        forall|i: int| from <= i < to ==> '0' <= #[trigger] s@[i] && s@[i] <= '9',
    ensures
        r.at == at && !(r.kind is List) && !(r.kind is Object),
        sized(r) && json(r) == formal::Json::Int(
            signed(minus, digits_value(s@.subrange(from as int, to as int))),
        ),
)]
fn integer(s: &[char], at: usize, minus: bool, from: usize, to: usize) -> Json {
    let kind = match whole(s, from, to) {
        Some(0x8000_0000_0000_0000) if minus => Kind::Int(i64::MIN),
        Some(n) => match i64::try_from(n) {
            Ok(n) => Kind::Int(if minus { -n } else { n }),
            Err(_) => Kind::Huge(minus, part(s, from, to)),
        },
        None => Kind::Huge(minus, part(s, from, to)),
    };
    Json { at, kind }
}

/// The number at a place, and where it ends.
#[verus_spec(r =>
    requires
        at <= s@.len(),
    ensures
        match r {
            Ok((j, end)) => at < end <= s@.len() && sized(j) && depth(json(j)) == 1 && within(j, s@.len())
                && number(s@.skip(at as int)) == Some((json(j), s@.skip(end as int))),
            Err(wrong) => wrong.at == at && number(s@.skip(at as int)) is None,
        },
)]
fn numeral(s: &[char], at: usize) -> Result<(Json, usize), Misread> {
    proof! { reveal(numbered); }
    let Some((from, point, end)) = extent(s, at) else {
        return Err(no_json(at));
    };
    let j = if end == point {
        integer(s, at, from != at, from, point)
    } else {
        let bits = opentide_real::read(part(s, at, end).as_str());
        if !finite(bits) {
            return Err(Misread {
                at,
                why: Why::TooLarge,
            });
        }
        Json {
            at,
            kind: Kind::Real(bits),
        }
    };
    proof! { lemma_leaf(); }
    Ok((j, end))
}

/// Whether a double is a number.
#[verus_spec(r =>
    ensures
        r == is_finite(bits),
)]
pub(crate) fn finite(bits: u64) -> bool {
    proof! {
        assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
        assert((bits >> 52) & 0x7ff == (bits / 0x10_0000_0000_0000) % 2048) by (bit_vector);
    }
    (bits >> 52) & 0x7ff != 0x7ff
}

/// Whether a word stands at a place.
#[verus_spec(r =>
    requires
        at <= s@.len(),
    ensures
        r == starts(s@.skip(at as int), word@),
        r ==> at + word@.len() <= s@.len() <= usize::MAX,
)]
fn stands(s: &[char], at: usize, word: &[char]) -> bool {
    if s.len() - at < word.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= word@.len(),
            at + word@.len() <= s@.len() <= usize::MAX,
            forall|k: int| 0 <= k < i ==> s@[at + k] == #[trigger] word@[k],
        decreases word@.len() - i,
    ))]
    while i < word.len() {
        if s[at + i] != word[i] {
            proof! { assert(s@.skip(at as int).take(word@.len() as int)[i as int] != word@[i as int]); }
            return false;
        }
        i += 1;
    }
    proof! { assert(s@.skip(at as int).take(word@.len() as int) =~= word@); }
    true
}

/// `null`, `true`, `false` or a number, at a place that is not white space.
#[verus_spec(r =>
    requires
        at < s@.len(),
        unspaced(s@.skip(at as int)) == s@.skip(at as int),
        s@[at as int] != '"' && s@[at as int] != '[' && s@[at as int] != '{',
    ensures
        match r {
            Ok((j, end)) => at < end <= s@.len() && sized(j) && depth(json(j)) == 1 && within(j, s@.len())
                && valued(s@.skip(at as int)) == Some((json(j), s@.skip(end as int))),
            Err(wrong) => wrong.at == at && valued(s@.skip(at as int)) is None,
        },
)]
fn simple(s: &[char], at: usize) -> Result<(Json, usize), Misread> {
    proof! {
        lemma_simple(s@.skip(at as int));
        lemma_leaf();
        lemma_on(s@, at as int, 4);
        lemma_on(s@, at as int, 5);
    }
    let (kind, long) = if stands(s, at, &['n', 'u', 'l', 'l']) {
        (Kind::Null, 4)
    } else if stands(s, at, &['t', 'r', 'u', 'e']) {
        (Kind::Bool(true), 4)
    } else if stands(s, at, &['f', 'a', 'l', 's', 'e']) {
        (Kind::Bool(false), 5)
    } else {
        return numeral(s, at);
    };
    Ok((Json { at, kind }, at + long))
}

/// The value at a place, when it nests no deeper than `deep`, and where it
/// ends; or a place where something is wrong.
#[verus_spec(r =>
    requires
        at <= s@.len(),
    ensures
        gives(valued(s@.skip(at as int)), s@, at as int, deep as nat, r),
    decreases deep, 0nat,
)]
fn value(s: &[char], at: usize, deep: usize) -> Result<(Json, usize), Misread> {
    let from = space(s, at);
    proof! { lemma_spaced(s@.skip(at as int)); }
    proof! {
        reveal(valued);
        lemma_leaf();
    }
    if from == s.len() {
        return Err(no_json(from));
    }
    if deep == 0 {
        return Err(Misread {
            at: from,
            why: Why::TooDeep,
        });
    }
    match s[from] {
        '"' => {
            proof! {
                lemma_skip(s@, from as int, 1);
                reveal(valued);
                lemma_leaf();
            }
            let (text, end) = string(s, from + 1)?;
            Ok((
                Json {
                    at: from,
                    kind: Kind::Str(text),
                },
                end,
            ))
        }
        '[' => list(s, from, deep),
        '{' => object(s, from, deep),
        _ => simple(s, from),
    }
}

/// The list at a place.
#[verus_spec(r =>
    requires
        at < s@.len() <= usize::MAX,
        deep > 0,
        s@[at as int] == '[',
        unspaced(s@.skip(at as int)) == s@.skip(at as int),
    ensures
        gives(valued(s@.skip(at as int)), s@, at as int, deep as nat, r),
    decreases deep - 1, 1nat,
)]
fn list(s: &[char], at: usize, deep: usize) -> Result<(Json, usize), Misread> {
    let inner = space(s, at + 1);
    let mut out: Vec<Json> = Vec::new();
    proof! {
        lemma_skip(s@, at as int, 1);
        lemma_opened(s@.skip(at as int), s@.skip(inner as int));
        lemma_after(Seq::empty(), Seq::empty(), itemed(s@.skip(inner as int)));
        assert(jsons(out@) =~= Seq::empty());
    }
    if is(s, inner, ']') {
        let j = Json {
            at,
            kind: Kind::List(out),
        };
        proof! {
            lemma_json(j);
            lemma_skip(s@, inner as int, 1);
            lemma_deepest(json(j), 0, 0);
        }
        return Ok((j, inner + 1));
    }
    let mut i = inner;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            deep > 0,
            at < inner <= i <= s@.len() <= usize::MAX,
            valued(s@.skip(at as int)) == match itemed(s@.skip(inner as int)) {
                Some((all, rest)) => Some((formal::Json::List(all), rest)),
                None => None,
            },
            itemed(s@.skip(inner as int)) == after(jsons(out@), itemed(s@.skip(i as int))),
            forall|k: int| 0 <= k < out@.len() ==> sized(#[trigger] out@[k]) && within(out@[k], s@.len())
                && depth(json(out@[k])) <= deep - 1,
        decreases s@.len() - i,
    ))]
    loop {
        let (j, end) = match value(s, i, deep - 1) {
            Ok(found) => found,
            Err(wrong) => {
                proof! { lemma_list(s@.skip(inner as int), jsons(out@), s@.skip(i as int), (deep - 1) as nat); }
                return Err(wrong);
            }
        };
        let next = space(s, end);
        proof! {
            lemma_items(s@.skip(i as int), json(j), s@.skip(end as int));
            lemma_after(jsons(out@), seq![json(j)], itemed(s@.skip(next as int).skip(1)));
            assert(jsons(out@.push(j)) =~= jsons(out@) + seq![json(j)]);
        }
        out.push(j);
        if is(s, next, ']') {
            let j = Json {
                at,
                kind: Kind::List(out),
            };
            proof! {
                lemma_json(j);
                lemma_skip(s@, next as int, 1);
                lemma_deepest(json(j), out@.len(), (deep - 1) as nat);
                assert forall|k: int| 0 <= k < out@.len() implies depth(#[trigger] jsons(out@)[k]) <= deep - 1 by {
                    assert(sized(out@[k]));
                }
            }
            return Ok((j, next + 1));
        }
        if !is(s, next, ',') {
            return Err(no_json(next));
        }
        proof! { lemma_skip(s@, next as int, 1); }
        i = next + 1;
    }
}

/// The name of the member at a place, and where its value starts.
#[verus_spec(r =>
    requires
        at <= s@.len(),
    ensures
        match r {
            Ok((name, end)) => {
                let here = s@.skip(at as int);
                let colon = string_rest(unspaced(here).skip(1))->Some_0.1;
                &&& at < end <= s@.len()
                &&& starts(unspaced(here), seq!['"'])
                &&& string_rest(unspaced(here).skip(1)) == Some((name@, colon))
                &&& starts(unspaced(colon), seq![':'])
                &&& unspaced(colon).len() <= here.len()
                &&& unspaced(colon).skip(1) == s@.skip(end as int)
            },
            Err(wrong) => wrong.at <= s@.len() && membered(s@.skip(at as int)) is None,
        },
)]
fn name(s: &[char], at: usize) -> Result<(String, usize), Misread> {
    proof! { reveal(membered); }
    let from = space(s, at);
    if !is(s, from, '"') {
        return Err(no_json(from));
    }
    proof! { lemma_skip(s@, from as int, 1); }
    let (name, end) = string(s, from + 1)?;
    let colon = space(s, end);
    if !is(s, colon, ':') {
        return Err(no_json(colon));
    }
    proof! { lemma_skip(s@, colon as int, 1); }
    Ok((name, colon + 1))
}

/// The object at a place.
#[verus_spec(r =>
    requires
        at < s@.len() <= usize::MAX,
        deep > 0,
        s@[at as int] == '{',
        unspaced(s@.skip(at as int)) == s@.skip(at as int),
    ensures
        gives(valued(s@.skip(at as int)), s@, at as int, deep as nat, r),
    decreases deep - 1, 1nat,
)]
fn object(s: &[char], at: usize, deep: usize) -> Result<(Json, usize), Misread> {
    let inner = space(s, at + 1);
    let mut out: Vec<(String, Json)> = Vec::new();
    proof! {
        lemma_skip(s@, at as int, 1);
        lemma_opened(s@.skip(at as int), s@.skip(inner as int));
        lemma_after(Seq::empty(), Seq::empty(), membered(s@.skip(inner as int)));
        assert(members(out@) =~= Seq::empty());
    }
    if is(s, inner, '}') {
        let j = Json {
            at,
            kind: Kind::Object(out),
        };
        proof! {
            lemma_json(j);
            lemma_skip(s@, inner as int, 1);
            lemma_deepest(json(j), 0, 0);
        }
        return Ok((j, inner + 1));
    }
    let mut i = inner;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            deep > 0,
            at < inner <= i <= s@.len() <= usize::MAX,
            valued(s@.skip(at as int)) == match membered(s@.skip(inner as int)) {
                Some((all, rest)) => Some((formal::Json::Object(all), rest)),
                None => None,
            },
            membered(s@.skip(inner as int)) == after(members(out@), membered(s@.skip(i as int))),
            forall|k: int| 0 <= k < out@.len() ==> sized((#[trigger] out@[k]).1) && within(out@[k].1, s@.len())
                && depth(json(out@[k].1)) <= deep - 1,
        decreases s@.len() - i,
    ))]
    loop {
        let (name, start) = name(s, i)?;
        proof_decl! { let ghost colon = string_rest(unspaced(s@.skip(i as int)).skip(1))->Some_0.1; }
        let (j, end) = match value(s, start, deep - 1) {
            Ok(found) => found,
            Err(wrong) => {
                proof! {
                    lemma_member(s@.skip(i as int), name@, colon);
                    lemma_object(s@.skip(inner as int), members(out@), s@.skip(i as int), (deep - 1) as nat);
                }
                return Err(wrong);
            }
        };
        let next = space(s, end);
        proof! {
            lemma_members(s@.skip(i as int), name@, colon, json(j), s@.skip(end as int));
            lemma_after(members(out@), seq![(name@, json(j))], membered(s@.skip(next as int).skip(1)));
            assert(members(out@.push((name, j))) =~= members(out@) + seq![(name@, json(j))]);
        }
        out.push((name, j));
        if is(s, next, '}') {
            let j = Json {
                at,
                kind: Kind::Object(out),
            };
            proof! {
                lemma_json(j);
                lemma_skip(s@, next as int, 1);
                lemma_deepest(json(j), out@.len(), (deep - 1) as nat);
                assert forall|k: int| 0 <= k < out@.len() implies depth((#[trigger] members(out@)[k]).1) <= deep - 1 by {
                    assert(sized(out@[k].1));
                }
            }
            return Ok((j, next + 1));
        }
        if !is(s, next, ',') {
            return Err(no_json(next));
        }
        proof! { lemma_skip(s@, next as int, 1); }
        i = next + 1;
    }
}

/// The JSON value a text writes, when it nests no deeper than [`DEEPEST`].
///
/// Proved: it is the value of the formal definition, and every place in it is
/// one of the text.
///
/// # Errors
///
/// Where something is wrong, and what. Proved: the place is in the text, or at
/// its end; and the definition has no value for the text, or, only where
/// [`Why::TooDeep`] is said, one that nests deeper.
#[verus_spec(r =>
    ensures
        match r {
            Ok(j) => read_json(text@) == Some(json(j)) && sized(j) && within(j, text@.len())
                && depth(json(j)) <= DEEPEST,
            Err(wrong) => wrong.at <= text@.len()
                && (read_json(text@) matches Some(j) ==> wrong.why is TooDeep && depth(j) > DEEPEST),
        },
)]
pub fn read_text(text: &str) -> Result<Json, Misread> {
    let s = characters(text);
    proof! {
        assert(s@.skip(0) =~= s@);
        reveal(valued);
    }
    let (j, end) = value(s.as_slice(), 0, DEEPEST)?;
    let rest = space(s.as_slice(), end);
    if rest < s.len() {
        Err(no_json(rest))
    } else {
        Ok(j)
    }
}

/// The characters of a text.
#[verus_spec(r =>
    ensures
        r@ == text@,
)]
pub fn characters(text: &str) -> Vec<char> {
    let mut out = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            out@ == it.seq().take(it.index@ as int),
            it.seq() == text@,
    ))]
    for c in text.chars() {
        out.push(c);
    }
    out
}
