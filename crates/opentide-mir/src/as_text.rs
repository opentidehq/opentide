//! A value as text (specs/mir.md, "Values").
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::address::{colon_text, ip_text, last_parts, longest_run, zero_run};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::in_base;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{
    self as formal, item_texts, json_text, member_texts, quoted, shown,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    civil, date, decimal, digit, duration_text, in_units, int_text, joined, last_digits,
    no_trailing_zeros, second, time_text, units,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value as Means;

use crate::keyed::one;
use crate::read::characters;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::write::{first, lemma_first};
use crate::write::{hex, integer, number, plain, real, some, string};

/// Writes the last so many digits of a number.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + last_digits(n as int, many as nat),
    decreases many,
)]
pub(crate) fn last(out: &mut String, n: u64, many: u32) {
    if many > 0 {
        last(out, n / 10, many - 1);
        let c = (48 + (n % 10) as u8) as char;
        proof! { assert(c == digit((n % 10) as int)); }
        out.push(c);
    }
    proof! { assert(out@ =~= old(out)@ + last_digits(n as int, many as nat)); }
}

/// A date's year, month and day.
#[verus_spec(r =>
    requires
        -200_000 <= days <= 200_000,
    ensures
        date(days as int) == (r.0 as int, r.1 as int, r.2 as int),
        1000 <= r.0 <= 3000,
        1 <= r.1 <= 12,
        1 <= r.2 <= 31,
)]
#[expect(clippy::cast_sign_loss, reason = "the day is counted from the year 0")]
pub(crate) fn date_of(days: i64) -> (u64, u64, u64) {
    let z = (days + 719_468) as u64;
    let era = z / 146_097;
    let doe = z % 146_097;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400;
    (if month <= 2 { year + 1 } else { year }, month, day)
}

/// The whole seconds before a time, and the nanoseconds since.
#[verus_spec(r =>
    ensures
        r.0 == at as int / second(),
        r.1 == at as int % second(),
        r.1 < 1_000_000_000,
        -9_300_000_000 < r.0 < 9_300_000_000,
)]
pub(crate) fn seconds(at: i64) -> (i64, u64) {
    parted(at, 1_000_000_000)
}

/// A number's quotient, rounded down, and what is left.
#[verus_spec(r =>
    requires
        1 < size <= 1_000_000_000,
    ensures
        r.0 == at as int / size as int,
        r.1 == at as int % size as int,
        r.1 < size,
)]
#[expect(clippy::cast_sign_loss, reason = "what is left is not below 0")]
pub(crate) fn parted(at: i64, size: i64) -> (i64, u64) {
    proof! {
        if at >= 0 {
            vstd::arithmetic::div_mod::lemma_mod_bound(at as int, size as int);
        }
    }
    if at >= 0 {
        (at / size, (at % size) as u64)
    } else {
        let above = -(at + 1);
        let (whole, rest) = (above / size, above % size);
        proof! {
            let (q, r) = (-(whole as int) - 1, size - 1 - rest);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(above as int, size as int);
            vstd::arithmetic::div_mod::lemma_mod_bound(above as int, size as int);
            vstd::arithmetic::mul::lemma_mul_is_commutative(size as int, whole as int);
            assert(at as int == q * size + r) by (nonlinear_arith)
                requires
                    above == -(at + 1),
                    above == whole * size + rest,
                    q == -(whole as int) - 1,
                    r == size - 1 - rest;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(at as int, size as int, q, r);
        }
        (-whole - 1, (size - 1 - rest) as u64)
    }
}

/// Writes a fraction of a second, without zeros at its end, and the point
/// before it; nothing for none.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + {
            let fraction = no_trailing_zeros(last_digits(nanos as int, 9));
            if fraction.len() == 0 { Seq::empty() } else { "."@ + fraction }
        },
)]
fn fraction(out: &mut String, nanos: u64) {
    let mut all = String::new();
    last(&mut all, nanos, 9);
    let digits = characters(all.as_str());
    proof! { assert(all@ =~= last_digits(nanos as int, 9)); }
    let mut many = digits.len();
    proof! { assert(digits@.take(many as int) =~= digits@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            many <= digits@.len(),
            no_trailing_zeros(digits@.take(many as int)) == no_trailing_zeros(digits@),
        invariant_except_break
            true,
        ensures
            no_trailing_zeros(digits@) == digits@.take(many as int),
        decreases many,
    ))]
    while many > 0 {
        if digits[many - 1] != '0' {
            break;
        }
        proof! {
            assert(digits@.take(many as int).drop_last() =~= digits@.take(many - 1));
        }
        many -= 1;
    }
    if many > 0 {
        plain(out, ".");
        some(out, &digits, 0, many);
        proof! { assert(digits@.subrange(0, many as int) =~= digits@.take(many as int)); }
    }
    proof! {
        let fraction = no_trailing_zeros(last_digits(nanos as int, 9));
        assert(fraction == digits@.take(many as int));
        assert(out@ =~= old(out)@ + if fraction.len() == 0 { Seq::empty() } else { "."@ + fraction });
    }
}

/// Writes a time: "RFC 3339 in UTC without trailing zeros".
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + time_text(at as int),
)]
fn time(out: &mut String, at: i64) {
    let (wall, nanos) = seconds(at);
    let (days, of_day) = parted(wall, 86_400);
    let (year, month, day) = date_of(days);
    last(out, year, 4);
    plain(out, "-");
    last(out, month, 2);
    plain(out, "-");
    last(out, day, 2);
    plain(out, "T");
    last(out, of_day / 3600, 2);
    plain(out, ":");
    last(out, of_day / 60 % 60, 2);
    plain(out, ":");
    last(out, of_day % 60, 2);
    fraction(out, nanos);
    plain(out, "Z");
    proof! {
        let c = civil("UTC"@, at as int);
        assert(c.year == year && c.month == month && c.day == day);
        assert(c.second == of_day && c.nano == nanos);
        assert(out@ =~= old(out)@ + time_text(at as int));
    }
}

/// A unit's name and length.
#[verus_spec(r =>
    requires
        i < 7,
    ensures
        units().len() == 7,
        (r.0@, r.1 as int) == units()[i as int],
        r.1 > 0,
)]
fn unit(i: usize) -> (&'static str, u64) {
    match i {
        0 => ("d", 86_400_000_000_000),
        1 => ("h", 3_600_000_000_000),
        2 => ("m", 60_000_000_000),
        3 => ("s", 1_000_000_000),
        4 => ("ms", 1_000_000),
        5 => ("us", 1_000),
        _ => ("ns", 1),
    }
}

/// Writes so many nanoseconds in the units from one on.
#[verus_spec(
    requires
        i <= 7,
    ensures
        final(out)@ == old(out)@ + in_units(n as int, i as nat),
    decreases 7 - i,
)]
fn from_unit(out: &mut String, n: u64, i: usize) {
    proof! { assert(units().len() == 7); }
    if i < 7 {
        let (name, size) = unit(i);
        let many = n / size;
        if many > 0 {
            number(out, many);
            plain(out, name);
        }
        from_unit(out, n % size, i + 1);
    }
    proof! { assert(out@ =~= old(out)@ + in_units(n as int, i as nat)); }
}

/// Writes a duration: "its units from `d` down, each once and none of 0".
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + duration_text(n as int),
)]
fn duration(out: &mut String, n: i64) {
    if n == 0 {
        plain(out, "0s");
        return;
    }
    if n < 0 {
        plain(out, "-");
        #[expect(clippy::cast_sign_loss, reason = "it is above 0")]
        let size = (-(n + 1)) as u64 + 1;
        from_unit(out, size, 0);
    } else {
        #[expect(clippy::cast_sign_loss, reason = "it is above 0")]
        let size = n as u64;
        from_unit(out, size, 0);
    }
    proof! { assert(out@ =~= old(out)@ + duration_text(n as int)); }
}

/// The last so many digits of a number in a base, each as a number.
#[verus_spec(r =>
    requires
        1 < base <= 0x1_0000,
    ensures
        r@.len() == many,
        r@.map_values(|p: u64| p as nat) == last_parts(n as int, base as int, many as nat),
    decreases many,
)]
#[expect(clippy::cast_possible_truncation, reason = "it is below the base")]
fn parts(n: u128, base: u128, many: u32) -> Vec<u64> {
    if many == 0 {
        let none = Vec::new();
        proof! {
            assert(none@.map_values(|p: u64| p as nat) =~= Seq::empty());
        }
        return none;
    }
    let mut all = parts(n / base, base, many - 1);
    proof_decl! { let ghost was = all@; }
    let last = (n % base) as u64;
    all.push(last);
    proof! {
        assert(all@.map_values(|p: u64| p as nat) =~= was.map_values(|p: u64| p as nat).push(
            last as nat));
    }
    all
}

/// Writes a number in hexadecimal.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + in_base(n as nat, 16),
    decreases n,
)]
fn sixteen(out: &mut String, n: u64) {
    if n >= 16 {
        sixteen(out, n / 16);
    }
    let c = hex((n % 16) as u8);
    out.push(c);
    proof! { assert(out@ =~= old(out)@ + in_base(n as nat, 16)); }
}

verus! {

/// Some numbers, as the definition has them.
pub open spec fn nats(of: Seq<u64>) -> Seq<nat> {
    of.map_values(|p: u64| p as nat)
}

} // verus!
/// How many groups of 0 stand in a row from a place on.
#[verus_spec(r =>
    requires
        at <= groups@.len(),
    ensures
        r == zero_run(nats(groups@), at as nat),
        r <= groups@.len() - at,
    decreases groups@.len() - at,
)]
fn zeros_from(groups: &Vec<u64>, at: usize) -> usize {
    if at < groups.len() && groups[at] == 0 {
        1 + zeros_from(groups, at + 1)
    } else {
        0
    }
}

/// Where the longest of these runs starts, up to a place.
#[verus_spec(r =>
    requires
        up_to < groups@.len(),
    ensures
        r == longest_run(nats(groups@), up_to as nat),
        r <= up_to,
    decreases up_to,
)]
fn longest(groups: &Vec<u64>, up_to: usize) -> usize {
    if up_to == 0 {
        return 0;
    }
    let before = longest(groups, up_to - 1);
    if zeros_from(groups, up_to) > zeros_from(groups, before) {
        up_to
    } else {
        before
    }
}

verus! {

/// Texts with one more behind them.
proof fn lemma_joined(of: Seq<Seq<char>>, more: Seq<char>, by: Seq<char>)
    ensures
        joined(of.push(more), by) == if of.len() == 0 {
            more
        } else {
            joined(of, by) + by + more
        },
{
    assert(of.push(more).drop_last() =~= of);
}

} // verus!
/// Writes groups in hexadecimal, from a place up to another, with a colon
/// between them.
#[verus_spec(
    requires
        from <= to <= groups@.len(),
    ensures
        final(out)@ == old(out)@ + colon_text(nats(groups@).subrange(from as int, to as int)),
)]
fn colons(out: &mut String, groups: &Vec<u64>, from: usize, to: usize) {
    proof_decl! {
        let ghost all = nats(groups@);
        let ghost text = |n: nat| in_base(n, 16);
    }
    let mut i = from;
    proof! {
        assert(all.subrange(from as int, from as int).map_values(text) =~= Seq::empty());
        assert(out@ =~= old(out)@ + colon_text(all.subrange(from as int, from as int)));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to <= groups@.len(),
            all == nats(groups@),
            text == |n: nat| in_base(n, 16),
            out@ == old(out)@ + colon_text(all.subrange(from as int, i as int)),
        decreases to - i,
    ))]
    while i < to {
        if i > from {
            out.push(':');
        }
        sixteen(out, groups[i]);
        proof! {
            let done = all.subrange(from as int, i as int);
            assert(all.subrange(from as int, i + 1).map_values(text) =~= done.map_values(text).push(
                in_base(all[i as int], 16)));
            lemma_joined(done.map_values(text), in_base(all[i as int], 16), seq![':']);
            assert(out@ =~= old(out)@ + colon_text(all.subrange(from as int, i + 1)));
        }
        i += 1;
    }
}

/// Writes the four numbers of an IPv4 address.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + ip_text(false, n as nat),
)]
fn points(out: &mut String, n: u128) {
    let of = parts(n, 256, 4);
    proof_decl! {
        let ghost all = nats(of@);
        let ghost text = |part: nat| decimal(part);
    }
    let mut i: usize = 0;
    proof! {
        assert(all.take(0).map_values(text) =~= Seq::empty());
        assert(out@ =~= old(out)@ + joined(all.take(0).map_values(text), seq!['.']));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all == nats(of@),
            text == |part: nat| decimal(part),
            out@ == old(out)@ + joined(all.take(i as int).map_values(text), seq!['.']),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if i > 0 {
            out.push('.');
        }
        number(out, of[i]);
        proof! {
            let done = all.take(i as int);
            assert(all.take(i + 1).map_values(text) =~= done.map_values(text).push(
                decimal(all[i as int])));
            lemma_joined(done.map_values(text), decimal(all[i as int]), seq!['.']);
            assert(out@ =~= old(out)@ + joined(all.take(i + 1).map_values(text), seq!['.']));
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
}

/// Writes an address: RFC 5952's form, every part in hexadecimal.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + ip_text(six, n as nat),
)]
fn address(out: &mut String, six: bool, n: u128) {
    if !six {
        points(out, n);
        return;
    }
    let groups = parts(n, 0x1_0000, 8);
    let at = longest(&groups, 7);
    let many = zeros_from(&groups, at);
    proof_decl! { let ghost all = nats(groups@); }
    if many < 2 {
        colons(out, &groups, 0, groups.len());
        proof! { assert(all.subrange(0, all.len() as int) =~= all); }
    } else {
        colons(out, &groups, 0, at);
        out.push(':');
        out.push(':');
        colons(out, &groups, at + many, groups.len());
        proof! {
            assert(all.subrange(0, at as int) =~= all.take(at as int));
            assert(all.subrange(at + many, all.len() as int) =~= all.skip(at + many));
            assert(out@ =~= old(out)@ + ip_text(six, n as nat));
        }
    }
}

/// Writes a `real` as text, "without a trailing `.0`", and a zero as `0`.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + formal::real_text(bits),
)]
fn short_real(out: &mut String, bits: u64) {
    if bits == 0x8000_0000_0000_0000 {
        plain(out, "0");
        return;
    }
    let mut all = String::new();
    real(&mut all, bits);
    let all = characters(all.as_str());
    let many = all.len();
    proof! {
        assert(all@ =~= formal::real_json(bits));
        assert(all@.subrange(0, many as int) =~= all@);
    }
    if many > 2 && all[many - 2] == '.' && all[many - 1] == '0' {
        some(out, &all, 0, many - 2);
        proof! { assert(all@.subrange(0, many - 2) =~= all@.take(many - 2)); }
    } else {
        some(out, &all, 0, many);
    }
}

/// Writes a text that a function writes, in quotes.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + quoted(match *of {
            Value::Time(n) => time_text(n as int),
            Value::Duration(n) => duration_text(n as int),
            Value::Ip(six, n) => ip_text(six, n as nat),
            _ => Seq::empty(),
        }),
)]
fn in_quotes(out: &mut String, of: &Value) {
    let mut text = String::new();
    match of {
        Value::Time(n) => time(&mut text, *n),
        Value::Duration(n) => duration(&mut text, *n),
        Value::Ip(six, n) => address(&mut text, *six, *n),
        _ => {}
    }
    proof! {
        assert(text@ =~= match *of {
            Value::Time(n) => time_text(n as int),
            Value::Duration(n) => duration_text(n as int),
            Value::Ip(six, n) => ip_text(six, n as nat),
            _ => Seq::empty(),
        });
    }
    string(out, text.as_str());
}

/// Writes a value as JSON.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + json_text(shown(value_of(*of))),
    decreases *of,
)]
pub(crate) fn as_json(out: &mut String, of: &Value) {
    match of {
        Value::Missing => plain(out, "null"),
        Value::Bool(b) => plain(out, if *b { "true" } else { "false" }),
        Value::Int(n) => integer(out, *n),
        Value::Real(bits) => real(out, *bits),
        Value::Str(s) => string(out, s),
        Value::Time(_) | Value::Duration(_) | Value::Ip(..) => in_quotes(out, of),
        Value::List(all) => list_json(out, all),
        Value::Map(all) => map_json(out, all),
    }
}

/// Writes a list as JSON.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + json_text(shown(Means::List(values_of(*of)))),
    decreases *of,
)]
fn list_json(out: &mut String, of: &Vec<Value>) {
    proof_decl! {
        let ghost j = shown(Means::List(values_of(*of)));
        let ghost all = item_texts(j->List_0);
    }
    out.push('[');
    let mut i: usize = 0;
    proof! {
        assert(all.take(0) =~= Seq::empty());
        assert(out@ =~= old(out)@ + seq!['['] + first(all, 0));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len() == all.len(),
            j == shown(Means::List(values_of(*of))),
            all == item_texts(j->List_0),
            out@ == old(out)@ + seq!['['] + first(all, i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if i > 0 {
            out.push(',');
        }
        as_json(out, &of[i]);
        proof! {
            lemma_first(all, i as int);
            assert(values_of(*of)[i as int] == value_of(of@[i as int]));
            assert(all[i as int] == json_text(shown(value_of(of@[i as int]))));
            assert(out@ =~= old(out)@ + seq!['['] + first(all, i + 1));
        }
        i += 1;
    }
    out.push(']');
    proof! {
        assert(all.take(all.len() as int) =~= all);
        assert(out@ =~= old(out)@ + json_text(j));
    }
}

verus! {

/// The members of a map as JSON.
pub open spec fn shown_members(of: Vec<(String, Value)>) -> Seq<Seq<char>> {
    member_texts(shown(Means::Map(record_of(of)))->Object_0)
}

/// One of them.
proof fn lemma_shown_member(of: Vec<(String, Value)>, i: int)
    ensures
        shown_members(of).len() == of@.len(),
        json_text(shown(Means::Map(record_of(of)))) == seq!['{'] + joined(
            shown_members(of),
            seq![','],
        ) + seq!['}'],
        0 <= i < of@.len() ==> shown_members(of)[i] == quoted(of@[i].0@) + seq![':'] + json_text(
            shown(value_of(of@[i].1)),
        ),
{
    let of_map = record_of(of);
    if 0 <= i < of@.len() {
        assert(of_map[i] == (of@[i].0@, value_of(of@[i].1)));
        assert(shown(Means::Map(of_map))->Object_0[i] == (of_map[i].0, shown(of_map[i].1)));
    }
}

} // verus!
/// Writes a map as JSON.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + json_text(shown(Means::Map(record_of(*of)))),
    decreases *of,
)]
fn map_json(out: &mut String, of: &Vec<(String, Value)>) {
    proof_decl! { let ghost all = shown_members(*of); }
    out.push('{');
    let mut i: usize = 0;
    proof! {
        lemma_shown_member(*of, 0);
        assert(all.take(0) =~= Seq::empty());
        assert(out@ =~= old(out)@ + seq!['{'] + first(all, 0));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len() == all.len(),
            all == shown_members(*of),
            out@ == old(out)@ + seq!['{'] + first(all, i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! {
            lemma_shown_member(*of, i as int);
            lemma_first(all, i as int);
        }
        if i > 0 {
            out.push(',');
        }
        string(out, &of[i].0);
        out.push(':');
        as_json(out, &of[i].1);
        proof! { assert(out@ =~= old(out)@ + seq!['{'] + first(all, i + 1)); }
        i += 1;
    }
    out.push('}');
    proof! {
        assert(all.take(all.len() as int) =~= all);
        assert(out@ =~= old(out)@ + (seq!['{'] + joined(all, seq![',']) + seq!['}']));
    }
}

/// A value as text; `None` for a missing one and for a list of several.
#[verus_spec(r =>
    ensures
        match r {
            Some(text) => formal::as_text(value_of(*of)) == Some(text@),
            None => formal::as_text(value_of(*of)) is None,
        },
)]
pub fn as_text(of: &Value) -> Option<String> {
    let of = one(of);
    let mut out = String::new();
    match of {
        Value::Missing | Value::List(_) => return None,
        Value::Bool(b) => plain(&mut out, if *b { "true" } else { "false" }),
        Value::Int(n) => integer(&mut out, *n),
        Value::Real(bits) => short_real(&mut out, *bits),
        Value::Str(s) => plain(&mut out, s),
        Value::Time(n) => time(&mut out, *n),
        Value::Duration(n) => duration(&mut out, *n),
        Value::Ip(six, n) => address(&mut out, *six, *n),
        Value::Map(all) => map_json(&mut out, all),
    }
    proof! {
        assert forall|t: Seq<char>| #[trigger] (Seq::<char>::empty() + t) == t by {
            assert(Seq::<char>::empty() + t =~= t);
        }
    }
    Some(out)
}
