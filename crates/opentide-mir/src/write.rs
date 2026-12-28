//! The text of a JSON value, as `opentide_semantics::json::json_text` has it:
//! without white space, and its members as they stand.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::form::{self, is_plain};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{
    escaped, hex as hex_digit, item_texts, json_text, laid_out, member_texts, quoted, real_json,
    zeros,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::is_finite;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{decimal, digit, int_text, joined};

use crate::json::{Json, Kind};
#[cfg(verus_keep_ghost)]
use crate::json::{json, jsons, lemma_json, members, sized};
use crate::read::characters;

verus! {

/// Whether a value can be written: its whole numbers fit an `int`, no object
/// names a member twice, and every `real` is a number.
pub open spec fn writable(j: Json) -> bool {
    sized(j) && is_plain(json(j)) && form::is_finite(json(j))
}

/// The first of some texts, with a `,` between them.
pub open spec fn first(of: Seq<Seq<char>>, n: int) -> Seq<char> {
    joined(of.take(n), seq![','])
}

/// One more of them.
pub(crate) proof fn lemma_first(of: Seq<Seq<char>>, n: int)
    requires
        0 <= n < of.len(),
    ensures
        first(of, 0) == Seq::<char>::empty(),
        first(of, n + 1) == if n == 0 {
            of[n]
        } else {
            first(of, n) + seq![','] + of[n]
        },
        first(of, of.len() as int) == joined(of, seq![',']),
{
    assert(of.take(n + 1).drop_last() =~= of.take(n));
    assert(of.take(of.len() as int) =~= of);
}

/// What a value holds is plain and finite where it is.
proof fn lemma_held(j: formal::Json, i: int)
    requires
        is_plain(j),
        form::is_finite(j),
    ensures
        j matches formal::Json::Int(n) ==> opentide_semantics::text::fits(n),
        j matches formal::Json::Real(bits) ==> is_finite(bits),
        j matches formal::Json::List(of) ==> 0 <= i < of.len() ==> is_plain(of[i])
            && form::is_finite(of[i]),
        j matches formal::Json::Object(of) ==> 0 <= i < of.len() ==> is_plain(of[i].1)
            && form::is_finite(of[i].1),
{
    reveal(is_plain);
    reveal(form::is_finite);
}

/// What a plain value holds is plain.
pub(crate) proof fn lemma_plain(j: formal::Json, i: int)
    requires
        is_plain(j),
    ensures
        j matches formal::Json::List(of) ==> 0 <= i < of.len() ==> is_plain(of[i]),
        j matches formal::Json::Object(of) ==> 0 <= i < of.len() ==> is_plain(of[i].1),
{
    reveal(is_plain);
}

/// What a value that can be written holds can be, too.
proof fn lemma_within(j: Json, i: int)
    requires
        writable(j),
    ensures
        !(j.kind is Huge),
        j.kind matches Kind::Real(bits) ==> is_finite(bits),
        j.kind matches Kind::List(of) ==> 0 <= i < of@.len() ==> {
            &&& writable(of@[i])
            &&& item_texts(jsons(of@))[i] == json_text(json(of@[i]))
        },
        j.kind matches Kind::Object(of) ==> 0 <= i < of@.len() ==> {
            &&& writable(of@[i].1)
            &&& member_texts(members(of@))[i] == quoted(of@[i].0@) + seq![':'] + json_text(
                json(of@[i].1),
            )
        },
{
    lemma_json(j);
    lemma_held(json(j), i);
    match j.kind {
        Kind::List(of) => {
            if 0 <= i < of@.len() {
                let all = jsons(of@);
                assert(json(j) == formal::Json::List(all));
                assert(is_plain(all[i]));
                assert(form::is_finite(all[i]));
                assert(sized(of@[i]));
                assert(all[i] == json(of@[i]));
                assert(item_texts(all)[i] == json_text(all[i]));
            }
        },
        Kind::Object(of) => {
            if 0 <= i < of@.len() {
                let all = members(of@);
                assert(json(j) == formal::Json::Object(all));
                assert(is_plain(all[i].1));
                assert(form::is_finite(all[i].1));
                assert(sized(of@[i].1));
                assert(all[i] == (of@[i].0@, json(of@[i].1)));
                assert(member_texts(all)[i] == quoted(all[i].0) + seq![':'] + json_text(all[i].1));
            }
        },
        _ => {},
    }
}

} // verus!

/// Writes a text as it is.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + text@,
)]
pub(crate) fn plain(out: &mut String, text: &str) {
    out.push_str(text);
}

/// Writes a number's digits.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + decimal(n as nat),
    decreases n,
)]
pub(crate) fn number(out: &mut String, n: u64) {
    if n >= 10 {
        number(out, n / 10);
    }
    let last = (n % 10) as u8;
    let c = (48 + last) as char;
    proof! {
        assert(c == digit((n % 10) as int));
        assert(n < 10 ==> seq![c] =~= decimal(n as nat));
    }
    out.push(c);
    proof! { assert(out@ =~= old(out)@ + decimal(n as nat)); }
}

/// Writes a whole number.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + int_text(n as int),
)]
pub(crate) fn integer(out: &mut String, n: i64) {
    if n < 0 {
        out.push('-');
        #[expect(clippy::cast_sign_loss, reason = "it is above 0")]
        let size = (-(n + 1)) as u64 + 1;
        number(out, size);
        proof! { assert(out@ =~= old(out)@ + int_text(n as int)); }
    } else {
        #[expect(clippy::cast_sign_loss, reason = "it is not below 0")]
        let size = n as u64;
        number(out, size);
    }
}

/// Writes so many zeros.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + zeros(many as int),
)]
fn nothing(out: &mut String, many: usize) {
    let mut i: usize = 0;
    proof! { assert(out@ =~= old(out)@ + zeros(0)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= many,
            out@ == old(out)@ + zeros(i as int),
        decreases many - i,
    ))]
    while i < many {
        out.push('0');
        i += 1;
        proof! { assert(out@ =~= old(out)@ + zeros(i as int)); }
    }
}

/// Writes the characters from a place up to another.
#[verus_spec(
    requires
        from <= to <= of@.len(),
    ensures
        final(out)@ == old(out)@ + of@.subrange(from as int, to as int),
)]
pub(crate) fn some(out: &mut String, of: &Vec<char>, from: usize, to: usize) {
    let mut i = from;
    proof! { assert(out@ =~= old(out)@ + of@.subrange(from as int, from as int)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to <= of@.len(),
            out@ == old(out)@ + of@.subrange(from as int, i as int),
        decreases to - i,
    ))]
    while i < to {
        out.push(of[i]);
        i += 1;
        proof! { assert(out@ =~= old(out)@ + of@.subrange(from as int, i as int)); }
    }
}

/// Writes some digits with a point among them, where no exponent is needed.
#[verus_spec(
    requires
        0 < digits@.len() <= 800,
        -6 < point <= 21,
    ensures
        final(out)@ == old(out)@ + laid_out(digits@, point as int),
)]
fn pointed(out: &mut String, digits: &Vec<char>, point: i32) {
    let many = digits.len();
    #[expect(
        clippy::cast_possible_truncation,
        clippy::cast_possible_wrap,
        reason = "800 at most"
    )]
    let long = many as i32;
    proof! { assert(digits@.subrange(0, many as int) =~= digits@); }
    if long <= point {
        some(out, digits, 0, many);
        nothing(out, before(point - long));
        plain(out, ".0");
        proof! {
            reveal_strlit(".0");
            assert(".0"@ =~= seq!['.', '0']);
            assert(out@ =~= old(out)@ + (digits@ + zeros(point - long) + seq!['.', '0']));
        }
    } else if point > 0 {
        let at = before(point);
        some(out, digits, 0, at);
        out.push('.');
        some(out, digits, at, many);
        proof! {
            assert(digits@.subrange(0, point as int) =~= digits@.take(point as int));
            assert(digits@.subrange(point as int, many as int) =~= digits@.skip(point as int));
            assert(out@ =~= old(out)@ + (digits@.take(point as int) + seq!['.'] + digits@.skip(point as int)));
        }
    } else {
        plain(out, "0.");
        nothing(out, before(0 - point));
        some(out, digits, 0, many);
        proof! {
            reveal_strlit("0.");
            assert("0."@ =~= seq!['0', '.']);
            assert(out@ =~= old(out)@ + (seq!['0', '.'] + zeros(-point) + digits@));
        }
    }
}

/// A small number that is not below 0.
#[verus_spec(r =>
    requires
        0 <= n,
    ensures
        r == n,
)]
#[expect(clippy::cast_sign_loss, reason = "it is not below 0")]
pub(crate) fn before(n: i32) -> usize {
    n as usize
}

/// Writes some digits with a point among them.
#[verus_spec(
    requires
        0 < digits@.len() <= 800,
        -800 <= point <= 800,
    ensures
        final(out)@ == old(out)@ + laid_out(digits@, point as int),
)]
fn layout(out: &mut String, digits: &Vec<char>, point: i32) {
    if -6 < point && point <= 21 {
        pointed(out, digits, point);
        return;
    }
    let many = digits.len();
    some(out, digits, 0, 1);
    if many > 1 {
        out.push('.');
        some(out, digits, 1, many);
    }
    proof! {
        assert(digits@.subrange(0, 1) =~= digits@.take(1));
        assert(digits@.subrange(1, many as int) =~= digits@.skip(1));
        assert(many == 1 ==> digits@.take(1) =~= digits@);
    }
    proof_decl! {
        let ghost first = if many > 1 { digits@.take(1) + seq!['.'] + digits@.skip(1) } else { digits@ };
    }
    proof! { assert(out@ =~= old(out)@ + first); }
    out.push('e');
    let power = if point > 0 {
        out.push('+');
        before(point - 1)
    } else {
        out.push('-');
        before(1 - point)
    };
    number(out, power as u64);
    proof! {
        let sign = if point > 0 { '+' } else { '-' };
        assert(out@ =~= old(out)@ + (first + seq!['e', sign] + decimal(power as nat)));
    }
}

/// Writes a `real`.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + real_json(bits),
)]
pub(crate) fn real(out: &mut String, bits: u64) {
    let (digits, point) = opentide_real::shortest(bits);
    let digits = characters(digits.as_str());
    if bits >= 0x8000_0000_0000_0000 {
        out.push('-');
    }
    layout(out, &digits, point);
    proof! { assert(out@ =~= old(out)@ + real_json(bits)); }
}

/// A digit of a number below 16.
#[verus_spec(r =>
    requires
        n < 16,
    ensures
        r == hex_digit(n as int),
)]
pub(crate) fn hex(n: u8) -> char {
    if n < 10 {
        (48 + n) as char
    } else {
        (87 + n) as char
    }
}

/// Writes a character inside a string.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + escaped(c),
)]
fn character(out: &mut String, c: char) {
    let short = match c {
        '"' => Some('"'),
        '\\' => Some('\\'),
        '\u{8}' => Some('b'),
        '\t' => Some('t'),
        '\n' => Some('n'),
        '\u{c}' => Some('f'),
        '\r' => Some('r'),
        _ => None,
    };
    if let Some(short) = short {
        out.push('\\');
        out.push(short);
    } else if (c as u32) < 0x20 {
        #[expect(clippy::cast_possible_truncation, reason = "below 32")]
        let n = c as u32 as u8;
        plain(out, "\\u00");
        proof! { reveal_strlit("\\u00"); }
        out.push(hex(n / 16));
        out.push(hex(n % 16));
    } else {
        out.push(c);
    }
    proof! { assert(out@ =~= old(out)@ + escaped(c)); }
}

/// Writes a string.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + quoted(text@),
)]
pub(crate) fn string(out: &mut String, text: &str) {
    let of = characters(text);
    out.push('"');
    proof_decl! { let ghost all = text@.map_values(|c: char| escaped(c)); }
    proof! {
        assert(all.take(0) =~= Seq::empty());
        assert(out@ =~= old(out)@ + seq!['"'] + all.take(0).flatten());
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            of@ == text@,
            all == text@.map_values(|c: char| escaped(c)),
            out@ == old(out)@ + seq!['"'] + all.take(i as int).flatten(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { crate::part::lemma_flat(all, i as int); }
        character(out, of[i]);
        i += 1;
        proof! { assert(out@ =~= old(out)@ + seq!['"'] + all.take(i as int).flatten()); }
    }
    out.push('"');
    proof! {
        assert(all.take(all.len() as int) =~= all);
        assert(out@ =~= old(out)@ + quoted(text@));
    }
}

/// Writes a value.
#[verus_spec(
    requires
        writable(*j),
    ensures
        final(out)@ == old(out)@ + json_text(json(*j)),
    decreases *j, 1nat,
)]
pub(crate) fn value(out: &mut String, j: &Json) {
    proof! {
        lemma_json(*j);
        lemma_within(*j, 0);
    }
    match &j.kind {
        Kind::Null => plain(out, "null"),
        Kind::Bool(b) => plain(out, if *b { "true" } else { "false" }),
        Kind::Int(n) => integer(out, *n),
        Kind::Huge(..) => {}
        Kind::Real(bits) => real(out, *bits),
        Kind::Str(s) => string(out, s),
        Kind::List(of) => {
            proof_with! { Ghost(*j) }
            list(out, of);
        }
        Kind::Object(of) => {
            proof_with! { Ghost(*j) }
            object(out, of);
        }
    }
}

/// Writes a list.
#[verus_spec(
    with Ghost(j): Ghost<Json>
    requires
        writable(j),
        j.kind == Kind::List(*of),
    ensures
        final(out)@ == old(out)@ + json_text(json(j)),
    decreases j, 0nat,
)]
fn list(out: &mut String, of: &Vec<Json>) {
    proof! {
        lemma_json(j);
        lemma_within(j, 0);
    }
    proof_decl! { let ghost all = item_texts(jsons(of@)); }
    out.push('[');
    proof! {
        assert(all.take(0) =~= Seq::empty());
        assert(out@ =~= old(out)@ + seq!['['] + first(all, 0));
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            writable(j),
            j.kind == Kind::List(*of),
            all == item_texts(jsons(of@)),
            out@ == old(out)@ + seq!['['] + first(all, i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! {
            lemma_within(j, i as int);
            lemma_first(all, i as int);
        }
        if i > 0 {
            out.push(',');
        }
        value(out, &of[i]);
        i += 1;
        proof! { assert(out@ =~= old(out)@ + seq!['['] + first(all, i as int)); }
    }
    out.push(']');
    proof! {
        assert(all.take(all.len() as int) =~= all);
        assert(out@ =~= old(out)@ + json_text(json(j)));
    }
}

/// Writes an object.
#[verus_spec(
    with Ghost(j): Ghost<Json>
    requires
        writable(j),
        j.kind == Kind::Object(*of),
    ensures
        final(out)@ == old(out)@ + json_text(json(j)),
    decreases j, 0nat,
)]
fn object(out: &mut String, of: &Vec<(String, Json)>) {
    proof! {
        lemma_json(j);
        lemma_within(j, 0);
    }
    proof_decl! { let ghost all = member_texts(members(of@)); }
    out.push('{');
    proof! {
        assert(all.take(0) =~= Seq::empty());
        assert(out@ =~= old(out)@ + seq!['{'] + first(all, 0));
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            writable(j),
            j.kind == Kind::Object(*of),
            all == member_texts(members(of@)),
            out@ == old(out)@ + seq!['{'] + first(all, i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! {
            lemma_within(j, i as int);
            lemma_first(all, i as int);
        }
        if i > 0 {
            out.push(',');
        }
        string(out, &of[i].0);
        out.push(':');
        value(out, &of[i].1);
        i += 1;
        proof! { assert(out@ =~= old(out)@ + seq!['{'] + first(all, i as int)); }
    }
    out.push('}');
    proof! {
        assert(all.take(all.len() as int) =~= all);
        assert(out@ =~= old(out)@ + json_text(json(j)));
    }
}
