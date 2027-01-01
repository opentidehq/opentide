//! The match of a pattern of `parse` with typed columns (#5995), of a parse that is not
//! relaxed: what the meaning says of its pieces, and what a pattern of the bits of
//! `opentide_semantics::lazy` finds.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::lazy::{Bit, Kind, is_first, is_token, meets, reaches, sooner};
use opentide_semantics::text::{digits_value, fold, is_number, leading, read_number, unsigned};
use opentide_semantics::unicode::unicode_space;
use opentide_semantics::value::{Text, Value};
use opentide_semantics::words::Case;
use vstd::prelude::*;

use super::meaning::tables::parsed::{
    allowed_there, before, covers_all, digit_run, ends_in_no_space_character, exponent_written,
    guid_bare, guid_written, has_match, has_no_space_character, hex_number, is_cut,
    is_decimal_digit, is_hex_character, is_match, is_scanned, is_split, mantissa_written, may_stop,
    reads, real_written, scanned_there, scanned_type, scans, starts_at, texts_from, token_at,
    trimmed_back, trimmed_front, typed_fit, white_alone, whole_written, without_sign, written_as,
};
use super::patterned::{
    all_plain, bits_from, covered_type, has_blank, has_gap, is_closed, is_plain, is_sought,
    kind_of, lemma_last_piece, lemma_tests, must_of, named, pattern_of, piece_bits, scan_bits,
};
use super::tree::Piece;
use super::types::Type;
use crate::clock::ten_to;

verus! {

// ------------------------------------------------------------------ the bits
/// The types whose columns are covered.
/// Whether the piece at `i` is a covered typed column.
pub(in crate::kql) open spec fn is_typed(parts: Seq<Piece>, i: int) -> bool {
    0 <= i < parts.len() && (parts[i] matches Piece::Column(_, ty, _) && covered_type(ty))
}

pub(in crate::kql) open spec fn all_scannable(parts: Seq<Piece>) -> bool {
    forall|i: int|
        0 <= i < parts.len() ==> match #[trigger] parts[i] {
            Piece::Skip | Piece::Text(_) => true,
            Piece::Column(_, ty, _) => ty == Type::Str || covered_type(ty),
            Piece::Unread => false,
        }
}

// ------------------------------------------------------------------ the premises
/// A character that a token may have.
pub(in crate::kql) open spec fn token_char(c: char) -> bool {
    ||| 'a' <= c && c <= 'z'
    ||| 'A' <= c && c <= 'Z'
    ||| '0' <= c && c <= '9'
    ||| c == '+' || c == '-' || c == '.' || c == '{' || c == '}' || c == '_'
}

/// The texts behind the piece at `i`, past a `*` that is directly behind.
pub(in crate::kql) open spec fn behind(parts: Seq<Piece>, i: int) -> Text {
    if i + 1 < parts.len() && parts[i + 1] is Skip {
        texts_from(parts, i + 2)
    } else {
        texts_from(parts, i + 1)
    }
}

/// Whether what stands behind the piece at `i` may be a part of its value, or is white space
/// other than one space: of that Kusto was not asked, so nothing is claimed of it.
pub(in crate::kql) open spec fn is_open(parts: Seq<Piece>, i: int) -> bool {
    let b = behind(parts, i);
    b.len() > 0 && (token_char(b[0]) || (white_alone(b) && b != seq![' ']))
}

pub(in crate::kql) open spec fn none_open(parts: Seq<Piece>) -> bool {
    forall|i: int| #[trigger] is_typed(parts, i) ==> !is_open(parts, i)
}

/// Behind a typed column there is nothing, a text, or a `*` with nothing or a text behind
/// it, and no text is empty. Without this the first split need not have the longest token:
/// `x:long y:long` of `12`.
pub(in crate::kql) open spec fn apart(parts: Seq<Piece>) -> bool {
    &&& forall|i: int|
        #![trigger is_typed(parts, i)]
        is_typed(parts, i) && i + 1 < parts.len() ==> parts[i + 1] is Text || (parts[i + 1] is Skip
            && (i + 2 < parts.len() ==> parts[i + 2] is Text))
    &&& forall|i: int|
        0 <= i < parts.len() ==> (#[trigger] parts[i] matches Piece::Text(t) ==> t@.len() > 0)
}

/// Optional sign, then 1 to `most` digits.
pub(in crate::kql) open spec fn plain_whole(t: Text, most: int) -> bool {
    digit_run(without_sign(t)) && without_sign(t).len() <= most
}

/// 1 to 15 digits, or 0 to 15, a `.` and 1 to 15.
pub(in crate::kql) open spec fn plain_mantissa(t: Text) -> bool {
    (digit_run(t) && t.len() <= 15) || exists|d: int|
        0 <= d <= 15 && d < t.len() && #[trigger] t[d] == '.' && (forall|k: int|
            0 <= k < d ==> is_decimal_digit(#[trigger] t[k])) && digit_run(t.skip(d + 1)) && t.len()
            - d - 1 <= 15
}

/// `e` or `E`, then a sign and 1 or 2 digits, or 2 digits.
pub(in crate::kql) open spec fn plain_exponent(t: Text) -> bool {
    &&& t.len() >= 3 && t.len() <= 4
    &&& t[0] == 'e' || t[0] == 'E'
    &&& if t[1] == '+' || t[1] == '-' {
        digit_run(t.skip(2))
    } else {
        t.len() == 3 && digit_run(t.skip(1))
    }
}

pub(in crate::kql) open spec fn plain_real(t: Text) -> bool {
    let u = without_sign(t);
    plain_mantissa(u) || exists|at: int|
        0 <= at <= u.len() && plain_mantissa(#[trigger] u.take(at)) && plain_exponent(u.skip(at))
}

pub(in crate::kql) open spec fn plain(ty: Type, t: Text) -> bool {
    match ty {
        Type::Long => plain_whole(t, 18),
        Type::Int => plain_whole(t, 9),
        Type::Real => plain_real(t),
        Type::Bool => fold(Case::Ascii, t) == "true"@ || fold(Case::Ascii, t) == "false"@
            || plain_whole(t, 18),
        Type::Guid => t.len() == 36 && guid_bare(t),
        _ => false,
    }
}

// ------------------------------------------------------------------ the pieces of a split
/// Where among the parts of a split those of the piece at `i` begin.
pub(in crate::kql) open spec fn off(parts: Seq<Piece>, i: int) -> int
    decreases i,
{
    if i <= 0 {
        if is_sought(parts) {
            1
        } else {
            0
        }
    } else {
        off(parts, i - 1) + piece_bits(parts, i - 1).len()
    }
}

pub(in crate::kql) open spec fn pieces(parts: Seq<Piece>, o: Seq<Text>) -> Seq<Text> {
    Seq::new(
        parts.len(),
        |i: int| o.subrange(off(parts, i), off(parts, i) + piece_bits(parts, i).len()).flatten(),
    )
}

pub(in crate::kql) open spec fn pre_of(parts: Seq<Piece>, o: Seq<Text>) -> Text {
    if is_sought(parts) {
        o[0]
    } else {
        Seq::empty()
    }
}

pub(in crate::kql) open spec fn token_of(parts: Seq<Piece>, o: Seq<Text>, i: int) -> Text {
    o[off(parts, i) + if has_blank(parts, i) {
        1int
    } else {
        0
    }]
}

/// No character of a token is white space. Which characters are, the meaning leaves to
/// Unicode's property, of which nothing here is known.
pub(in crate::kql) open spec fn token_blind() -> bool {
    forall|c: char| #[trigger] token_char(c) ==> !unicode_space(c)
}

// ------------------------------------------------------------------ the statements
/// Where the bits find nothing there is no match.
pub(in crate::kql) open spec fn none_claim(parts: Seq<Piece>, s: Text) -> bool {
    (forall|o: Seq<Text>| !#[trigger] reaches(scan_bits(parts), is_closed(parts), s, 0, o))
        ==> !has_match(s, parts, false)
}

/// Where the first split has plain tokens, a `real`'s and a `guid`'s of a value that is
/// there, its pieces are the match.
pub(in crate::kql) open spec fn one_claim(parts: Seq<Piece>, s: Text, o: Seq<Text>) -> bool {
    parts.len() > 0 && all_scannable(parts) && apart(parts) && none_open(parts) && token_blind()
        && is_first(scan_bits(parts), is_closed(parts), s, 0, o) && (forall|i: int| #[trigger]
        is_typed(parts, i) ==> (parts[i] matches Piece::Column(_, ty, _) && plain(
            ty,
            token_of(parts, o, i),
        ) && (ty == Type::Real || ty == Type::Guid ==> scans(ty, token_of(parts, o, i))))) ==> {
        &&& is_match(s, parts, false, pre_of(parts, o), pieces(parts, o))
        &&& forall|i: int| #[trigger]
            is_typed(parts, i) ==> trimmed_back(trimmed_front(pieces(parts, o)[i])) == token_of(
                parts,
                o,
                i,
            )
    }
}

// ------------------------------------------------------------------ characters and tokens
proof fn lemma_digits_are_token(t: Text, k: int)
    requires
        digit_run(t),
        0 <= k < t.len(),
    ensures
        token_char(t[k]),
{
    assert(is_decimal_digit(t[k]));
}

proof fn lemma_hex_chars(t: Text, k: int)
    requires
        hex_number(t),
        0 <= k < t.len(),
    ensures
        token_char(t[k]),
{
    if k >= 2 {
        assert(is_hex_character(t[k]));
    }
}

proof fn lemma_signed(t: Text, k: int)
    requires
        0 <= k < t.len(),
        k >= t.len() - without_sign(t).len() ==> token_char(
            without_sign(t)[k - (t.len() - without_sign(t).len())],
        ),
    ensures
        token_char(t[k]),
{
}

proof fn lemma_whole_chars(t: Text, k: int)
    requires
        whole_written(t),
        0 <= k < t.len(),
    ensures
        token_char(t[k]),
{
    if hex_number(t) {
        lemma_hex_chars(t, k);
    } else {
        let u = without_sign(t);
        let j = k - (t.len() - u.len());
        if j >= 0 {
            lemma_digits_are_token(u, j);
        }
        lemma_signed(t, k);
    }
}

proof fn lemma_mantissa_chars(t: Text, k: int)
    requires
        mantissa_written(t),
        0 <= k < t.len(),
    ensures
        token_char(t[k]),
{
    if digit_run(t) {
        lemma_digits_are_token(t, k);
    } else {
        let d = choose|d: int|
            0 <= d < t.len() && #[trigger] t[d] == '.' && (forall|j: int|
                0 <= j < d ==> is_decimal_digit(#[trigger] t[j])) && digit_run(t.skip(d + 1));
        if k < d {
            assert(is_decimal_digit(t[k]));
        } else if k > d {
            lemma_digits_are_token(t.skip(d + 1), k - d - 1);
        }
    }
}

proof fn lemma_exponent_chars(t: Text, k: int)
    requires
        exponent_written(t),
        0 <= k < t.len(),
    ensures
        token_char(t[k]),
{
    if k >= 2 {
        lemma_digits_are_token(t.skip(2), k - 2);
    }
}

proof fn lemma_word_chars(t: Text, w: Text, k: int)
    requires
        fold(Case::Ascii, t) == w,
        0 <= k < t.len(),
        forall|j: int| 0 <= j < w.len() ==> 'a' <= #[trigger] w[j] && w[j] <= 'z',
    ensures
        token_char(t[k]),
{
    assert(fold(Case::Ascii, t)[k] == opentide_semantics::text::ascii_lower(t[k]));
    assert('a' <= w[k] && w[k] <= 'z');
}

proof fn lemma_real_chars(t: Text, k: int)
    requires
        real_written(t),
        0 <= k < t.len(),
    ensures
        token_char(t[k]),
{
    reveal_strlit("inf");
    reveal_strlit("nan");
    let u = without_sign(t);
    let j = k - (t.len() - u.len());
    if hex_number(t) {
        lemma_hex_chars(t, k);
    } else {
        if j >= 0 {
            if fold(Case::Ascii, u) == "inf"@ {
                lemma_word_chars(u, "inf"@, j);
            } else if fold(Case::Ascii, u) == "nan"@ {
                lemma_word_chars(u, "nan"@, j);
            } else if mantissa_written(u) {
                lemma_mantissa_chars(u, j);
            } else {
                let at = choose|at: int|
                    0 <= at <= u.len() && mantissa_written(#[trigger] u.take(at))
                        && exponent_written(u.skip(at));
                if j < at {
                    lemma_mantissa_chars(u.take(at), j);
                } else {
                    lemma_exponent_chars(u.skip(at), j - at);
                }
            }
        }
        lemma_signed(t, k);
    }
}

proof fn lemma_guid_chars(t: Text, k: int)
    requires
        guid_written(t),
        0 <= k < t.len(),
    ensures
        token_char(t[k]),
{
    if guid_bare(t) {
        lemma_bare_chars(t, k);
    } else if 0 < k < t.len() - 1 {
        lemma_bare_chars(t.subrange(1, t.len() - 1), k - 1);
    }
}

proof fn lemma_bare_chars(t: Text, k: int)
    requires
        guid_bare(t),
        0 <= k < t.len(),
    ensures
        token_char(t[k]),
{
    if t.len() == 32 {
        assert(is_hex_character(t[k]));
    } else {
        assert(k == 8 || k == 13 || k == 18 || k == 23 ==> t[k] == '-');
    }
}

/// Every character of a token that is written is one that a token may have.
pub(in crate::kql) proof fn lemma_token_chars(ty: Type, t: Text, k: int)
    requires
        written_as(ty, t),
        0 <= k < t.len(),
    ensures
        token_char(t[k]),
{
    reveal_strlit("true");
    reveal_strlit("false");
    match ty {
        Type::Int | Type::Long => lemma_whole_chars(t, k),
        Type::Real => lemma_real_chars(t, k),
        Type::Bool => if fold(Case::Ascii, t) == "true"@ {
            lemma_word_chars(t, "true"@, k);
        } else if fold(Case::Ascii, t) == "false"@ {
            lemma_word_chars(t, "false"@, k);
        } else {
            lemma_whole_chars(t, k);
        },
        Type::Guid => lemma_guid_chars(t, k),
        _ => {},
    }
}

// ------------------------------------------------------------------ the longest start
/// A start that a token character does not follow is longer than no start that scans: where
/// what follows a token is not one, no longer start scans.
pub(in crate::kql) proof fn lemma_longest(ty: Type, rest: Text, a: int, b: int)
    requires
        0 <= a <= b <= rest.len(),
        b < rest.len() ==> !token_char(rest[b]),
    ensures
        forall|n: int| b < n <= rest.len() ==> !scans(ty, #[trigger] rest.subrange(a, n)),
{
    assert forall|n: int| b < n <= rest.len() implies !scans(
        ty,
        #[trigger] rest.subrange(a, n),
    ) by {
        let t = rest.subrange(a, n);
        if written_as(ty, t) {
            assert(t[b - a] == rest[b]);
            lemma_token_chars(ty, t, b - a);
        }
    }
}

// ------------------------------------------------------------------ from pieces to bits
/// A token that is written is one that the bit takes.
proof fn lemma_written_is_token(ty: Type, t: Text)
    requires
        covered_type(ty),
        written_as(ty, t),
    ensures
        is_token(kind_of(ty), t),
{
    if ty == Type::Real {
        lemma_written_real(t);
    } else if ty == Type::Guid {
        lemma_written_guid(t);
    } else if ty == Type::Bool {
        reveal_strlit("true");
        reveal_strlit("false");
        if fold(Case::Ascii, t) == "true"@ {
            lemma_written_word(t, "true"@, opentide_semantics::lazy::true_word());
        } else if fold(Case::Ascii, t) == "false"@ {
            lemma_written_word(t, "false"@, opentide_semantics::lazy::false_word());
        } else {
            lemma_written_whole(t);
        }
    } else {
        lemma_written_whole(t);
    }
}

proof fn lemma_written_whole(t: Text)
    requires
        whole_written(t),
    ensures
        opentide_semantics::lazy::is_whole(t),
{
    let u = t.skip(opentide_semantics::lazy::signs(t));
    if hex_number(t) {
        assert(u =~= t);
        assert forall|k: int| 2 <= k < u.len() implies opentide_semantics::lazy::is_hex_digit(
            #[trigger] u[k],
        ) by {
            assert(is_hex_character(t[k]));
        }
        assert(opentide_semantics::lazy::is_hexadecimal(u));
    } else {
        assert(u =~= without_sign(t));
        assert forall|k: int| 0 <= k < u.len() implies opentide_semantics::lazy::is_digit(
            #[trigger] u[k],
        ) by {
            assert(is_decimal_digit(without_sign(t)[k]));
        }
        assert(opentide_semantics::lazy::is_decimal(u));
    }
}

proof fn lemma_written_word(t: Text, w: Text, pairs: Seq<(char, char)>)
    requires
        fold(Case::Ascii, t) == w,
        pairs.len() == w.len(),
        forall|k: int|
            0 <= k < w.len() ==> 'a' <= #[trigger] w[k] && w[k] <= 'z' && pairs[k].1 == w[k]
                && pairs[k].0 as u32 + 32 == w[k] as u32,
    ensures
        opentide_semantics::lazy::is_word(t, pairs),
{
    assert(fold(Case::Ascii, t).len() == t.len());
    assert forall|k: int| 0 <= k < pairs.len() implies t[0 + k] == (#[trigger] pairs[k]).0 || t[0
        + k] == pairs[k].1 by {
        assert(fold(Case::Ascii, t)[k] == opentide_semantics::text::ascii_lower(t[k]));
        assert(w[k] == opentide_semantics::text::ascii_lower(t[k]));
    }
}

proof fn lemma_written_guid(t: Text)
    requires
        guid_written(t),
    ensures
        opentide_semantics::lazy::is_guid(t),
{
    if guid_bare(t) {
        lemma_bare_guid_chars(t);
        assert(opentide_semantics::lazy::is_guid_char(t[0]));
        assert(opentide_semantics::lazy::is_guid_char(t[t.len() - 1]));
    } else {
        let u = t.subrange(1, t.len() - 1);
        lemma_bare_guid_chars(u);
        assert(t[t.len() - 1] == '}');
        assert forall|k: int| 1 <= k < t.len() - 1 implies opentide_semantics::lazy::is_guid_char(
            #[trigger] t[k],
        ) by {
            assert(u[k - 1] == t[k]);
        }
    }
}

proof fn lemma_bare_guid_chars(t: Text)
    requires
        guid_bare(t),
    ensures
        t.len() >= 32,
        forall|k: int| 0 <= k < t.len() ==> opentide_semantics::lazy::is_guid_char(#[trigger] t[k]),
{
    assert forall|k: int| 0 <= k < t.len() implies opentide_semantics::lazy::is_guid_char(
        #[trigger] t[k],
    ) by {
        if t.len() == 32 {
            assert(is_hex_character(t[k]));
        } else {
            assert(k == 8 || k == 13 || k == 18 || k == 23 ==> t[k] == '-');
        }
    }
}

proof fn lemma_written_real(t: Text)
    requires
        real_written(t),
    ensures
        opentide_semantics::lazy::is_real(t),
{
    reveal_strlit("inf");
    reveal_strlit("nan");
    let u = t.skip(opentide_semantics::lazy::signs(t));
    if hex_number(t) {
        assert(hex_number(t) ==> whole_written(t));
        lemma_written_whole(t);
        assert(u =~= t);
        assert(!opentide_semantics::lazy::is_decimal(u)) by {
            assert(!opentide_semantics::lazy::is_digit(u[1]));
        }
    } else {
        assert(u =~= without_sign(t));
        if fold(Case::Ascii, u) == "inf"@ {
            lemma_written_word(u, "inf"@, opentide_semantics::lazy::inf_word());
        } else if fold(Case::Ascii, u) == "nan"@ {
            lemma_written_word(u, "nan"@, opentide_semantics::lazy::nan_word());
        } else if mantissa_written(u) {
            lemma_written_mantissa(u);
            assert(u.take(u.len() as int) =~= u);
        } else {
            let at = choose|at: int|
                0 <= at <= u.len() && mantissa_written(#[trigger] u.take(at)) && exponent_written(
                    u.skip(at),
                );
            lemma_written_mantissa(u.take(at));
            lemma_written_exponent(u.skip(at));
        }
    }
}

proof fn lemma_written_mantissa(t: Text)
    requires
        mantissa_written(t),
    ensures
        opentide_semantics::lazy::is_mantissa(t),
{
    if digit_run(t) {
        assert forall|k: int| 0 <= k < t.len() implies opentide_semantics::lazy::is_digit(
            #[trigger] t[k],
        ) by {
            assert(is_decimal_digit(t[k]));
        }
    } else {
        let d = choose|d: int|
            0 <= d < t.len() && #[trigger] t[d] == '.' && (forall|j: int|
                0 <= j < d ==> is_decimal_digit(#[trigger] t[j])) && digit_run(t.skip(d + 1));
        assert forall|k: int| 0 <= k < d implies opentide_semantics::lazy::is_digit(
            #[trigger] t[k],
        ) by {
            assert(is_decimal_digit(t[k]));
        }
        let v = t.skip(d + 1);
        assert forall|k: int| 0 <= k < v.len() implies opentide_semantics::lazy::is_digit(
            #[trigger] v[k],
        ) by {
            assert(is_decimal_digit(v[k]));
        }
    }
}

proof fn lemma_written_exponent(t: Text)
    requires
        exponent_written(t),
    ensures
        opentide_semantics::lazy::is_exponent(t),
{
    assert forall|k: int|
        1 + opentide_semantics::lazy::signs(t.skip(1)) <= k
            < t.len() implies opentide_semantics::lazy::is_digit(#[trigger] t[k]) by {
        if k >= 2 {
            assert(is_decimal_digit(t.skip(2)[k - 2]));
        }
    }
}

/// Texts one behind the other, as one.
proof fn lemma_joins(x: Seq<Text>, y: Seq<Text>)
    ensures
        (x + y).flatten() == x.flatten() + y.flatten(),
    decreases x.len(),
{
    if x.len() == 0 {
        assert(x + y =~= y);
        assert(x.flatten() =~= Seq::empty());
        assert(x.flatten() + y.flatten() =~= y.flatten());
    } else {
        assert((x + y).drop_first() =~= x.drop_first() + y);
        lemma_joins(x.drop_first(), y);
        assert((x + y).flatten() =~= x.flatten() + y.flatten());
    }
}

proof fn lemma_one_text(p: Text)
    ensures
        seq![p].flatten() == p,
{
    assert(seq![p].drop_first() =~= Seq::empty());
    assert(seq![p].drop_first().flatten() =~= Seq::empty());
    assert(seq![p].flatten() =~= p);
}

/// One bit in front of others that reach.
proof fn lemma_cons(
    bit: Bit,
    bits: Seq<Bit>,
    closed: bool,
    s: Text,
    at: nat,
    part: Text,
    of: Seq<Text>,
)
    requires
        at + part.len() <= s.len(),
        part == s.subrange(at as int, (at + part.len()) as int),
        bit matches Bit::Letters(t) ==> part == t,
        meets(bit, part),
        reaches(bits, closed, s, at + part.len(), of),
    ensures
        reaches(seq![bit] + bits, closed, s, at, seq![part] + of),
{
    assert((seq![bit] + bits).skip(1) =~= bits);
    assert((seq![part] + of).skip(1) =~= of);
}

/// The parts that a typed column's text is of the bits, its token from `a` to `b`.
spec fn typed_head(parts: Seq<Piece>, i: int, of: Text, a: int, b: int) -> Seq<Text> {
    (if has_blank(parts, i) {
        seq![of.take(a)]
    } else {
        Seq::empty()
    }) + seq![of.subrange(a, b)] + (if has_gap(parts, i) {
        seq![of.skip(b)]
    } else {
        Seq::empty()
    })
}

/// What the meaning asks of what the piece at `i` takes at a place of a text.
spec fn taken_there(parts: Seq<Piece>, i: int, s: Text, at: nat, of: Text) -> bool {
    &&& at + of.len() <= s.len()
    &&& of == s.subrange(at as int, (at + of.len()) as int)
    &&& match parts[i] {
        Piece::Text(t) => of == t@,
        _ => allowed_there(parts, i, of),
    }
    &&& is_typed(parts, i) ==> scanned_there(parts, i, s.skip(at as int), of)
}

/// What the token of a typed column's part gives the bits.
proof fn lemma_token_facts(parts: Seq<Piece>, i: int, rest: Text, of: Text) -> (r: (int, int))
    requires
        is_typed(parts, i),
        scanned_there(parts, i, rest, of),
    ensures
        token_at(parts, i, rest, of, r.0, r.1),
        0 <= r.0 <= r.1 <= of.len(),
        white_alone(of.take(r.0)),
        white_alone(of.skip(r.1)),
        is_token(
            kind_of(
                match parts[i] {
                    Piece::Column(_, ty, _) => ty,
                    _ => Type::Str,
                },
            ),
            of.subrange(r.0, r.1),
        ),
        !has_blank(parts, i) ==> r.0 == 0,
        !has_gap(parts, i) ==> r.1 == of.len(),
        texts_from(parts, i + 1) == seq![' '] ==> forall|k: int|
            r.1 <= k < of.len() ==> #[trigger] of[k] != ' ',
{
    let (a, b) = choose|a: int, b: int| #[trigger] token_at(parts, i, rest, of, a, b);
    let ty = match parts[i] {
        Piece::Column(_, ty, _) => ty,
        _ => Type::Str,
    };
    let tok = of.subrange(a, b);
    assert(written_as(ty, tok));
    lemma_written_is_token(ty, tok);
    (a, b)
}

proof fn lemma_typed_to_bits(
    parts: Seq<Piece>,
    i: int,
    closed: bool,
    s: Text,
    at: nat,
    of: Text,
    tail: Seq<Text>,
) -> (head: Seq<Text>)
    requires
        is_typed(parts, i),
        at + of.len() <= s.len(),
        of == s.subrange(at as int, (at + of.len()) as int),
        scanned_there(parts, i, s.skip(at as int), of),
        reaches(bits_from(parts, i + 1), closed, s, at + of.len(), tail),
    ensures
        reaches(bits_from(parts, i), closed, s, at, head + tail),
        exists|a: int, b: int| #[trigger]
            token_at(parts, i, s.skip(at as int), of, a, b) && head == typed_head(
                parts,
                i,
                of,
                a,
                b,
            ),
{
    hide(reaches);
    hide(is_token);
    hide(texts_from);
    hide(scanned_there);
    let (a, b) = lemma_token_facts(parts, i, s.skip(at as int), of);
    let more = bits_from(parts, i + 1);
    let (w1, tok, w2) = (of.take(a), of.subrange(a, b), of.skip(b));
    assert(w1 =~= s.subrange(at as int, at + a));
    assert(tok =~= s.subrange(at + a, at + b));
    assert(w2 =~= s.subrange(at + b, (at + of.len()) as int));
    let space = texts_from(parts, i + 1) == seq![' '];
    let (bits2, of2) = if has_gap(parts, i) {
        let gap = Bit::Gap(space);
        assert(meets(gap, w2)) by {
            assert forall|k: int| 0 <= k < w2.len() implies opentide_semantics::lazy::is_white(
                #[trigger] w2[k],
            ) && (space ==> w2[k] != ' ') by {
                assert(w2[k] == of[b + k]);
                assert(unicode_space(w2[k]));
            }
        }
        lemma_cons(gap, more, closed, s, (at + b) as nat, w2, tail);
        (seq![gap] + more, seq![w2] + tail)
    } else {
        assert(b == of.len());
        (more, tail)
    };
    let token = Bit::Token(
        kind_of(
            match parts[i] {
                Piece::Column(_, ty, _) => ty,
                _ => Type::Str,
            },
        ),
    );
    lemma_cons(token, bits2, closed, s, (at + a) as nat, tok, of2);
    let (bits1, of1) = (seq![token] + bits2, seq![tok] + of2);
    if has_blank(parts, i) {
        assert(meets(Bit::Blank, w1)) by {
            assert forall|k: int| 0 <= k < w1.len() implies opentide_semantics::lazy::is_white(
                #[trigger] w1[k],
            ) by {
                assert(unicode_space(w1[k]));
            }
        }
        lemma_cons(Bit::Blank, bits1, closed, s, at, w1, of1);
        assert(bits_from(parts, i) =~= seq![Bit::Blank] + bits1);
        let head = if has_gap(parts, i) {
            seq![w1, tok, w2]
        } else {
            seq![w1, tok]
        };
        assert(head + tail =~= seq![w1] + of1);
        assert(head =~= typed_head(parts, i, of, a, b));
        head
    } else {
        assert(a == 0);
        assert(bits_from(parts, i) =~= bits1);
        let head = if has_gap(parts, i) {
            seq![tok, w2]
        } else {
            seq![tok]
        };
        assert(head + tail =~= of1);
        assert(head =~= typed_head(parts, i, of, a, b));
        head
    }
}

proof fn lemma_piece_to_bits(
    parts: Seq<Piece>,
    i: int,
    closed: bool,
    s: Text,
    at: nat,
    of: Text,
    tail: Seq<Text>,
) -> (head: Seq<Text>)
    requires
        all_scannable(parts),
        0 <= i < parts.len(),
        taken_there(parts, i, s, at, of),
        reaches(bits_from(parts, i + 1), closed, s, at + of.len(), tail),
    ensures
        reaches(bits_from(parts, i), closed, s, at, head + tail),
        !is_typed(parts, i) ==> head == seq![of],
        is_typed(parts, i) ==> exists|a: int, b: int| #[trigger]
            token_at(parts, i, s.skip(at as int), of, a, b) && head == typed_head(
                parts,
                i,
                of,
                a,
                b,
            ),
{
    if is_typed(parts, i) {
        lemma_typed_to_bits(parts, i, closed, s, at, of, tail)
    } else {
        let more = bits_from(parts, i + 1);
        assert(piece_bits(parts, i).len() == 1);
        let bit = piece_bits(parts, i)[0];
        assert(meets(bit, of)) by {
            if !(parts[i] is Text) {
                lemma_held_meets(parts, i, of);
            }
        }
        lemma_cons(bit, more, closed, s, at, of, tail);
        assert(bits_from(parts, i) =~= seq![bit] + more);
        seq![of]
    }
}

proof fn lemma_held_meets(parts: Seq<Piece>, i: int, of: Text)
    requires
        all_scannable(parts),
        0 <= i < parts.len(),
        !is_typed(parts, i),
        !(parts[i] is Text),
        allowed_there(parts, i, of),
    ensures
        meets(piece_bits(parts, i)[0], of),
{
    assert(parts[i] is Skip || parts[i] is Column);
    if has_no_space_character(of) {
        let k = choose|k: int| 0 <= k < of.len() && #[trigger] of[k] != ' ';
        assert(opentide_semantics::lazy::has_solid(of));
    }
    assert(opentide_semantics::lazy::ends_solid(of) == ends_in_no_space_character(of));
}

/// The pieces from `i` on of a split that the meaning allows give parts that reach.
proof fn lemma_rest_to_bits(parts: Seq<Piece>, s: Text, pre: Text, of: Seq<Text>, i: int) -> (r:
    Seq<Text>)
    requires
        all_scannable(parts),
        is_split(s, parts, pre, of),
        typed_fit(s, parts, false, pre, of),
        0 <= i <= parts.len(),
    ensures
        reaches(bits_from(parts, i), is_closed(parts), s, starts_at(pre, of, i) as nat, r),
    decreases parts.len() - i,
{
    let at = starts_at(pre, of, i);
    let all = pre + of.flatten();
    assert(of.take(i) + of.skip(i) =~= of);
    lemma_joins(of.take(i), of.skip(i));
    if i == parts.len() {
        assert(of.take(i) =~= of);
        assert(bits_from(parts, i) =~= Seq::empty());
        Seq::empty()
    } else {
        let tail = lemma_rest_to_bits(parts, s, pre, of, i + 1);
        assert(of.take(i + 1) =~= of.take(i) + seq![of[i]]);
        lemma_joins(of.take(i), seq![of[i]]);
        lemma_one_text(of[i]);
        assert(starts_at(pre, of, i + 1) == at + of[i].len());
        assert(of.skip(i) =~= seq![of[i]] + of.skip(i + 1));
        lemma_joins(seq![of[i]], of.skip(i + 1));
        assert(all =~= pre + of.take(i).flatten() + of[i] + of.skip(i + 1).flatten());
        assert(of[i] =~= all.subrange(at, at + of[i].len()));
        assert(of[i] =~= s.subrange(at, at + of[i].len()));
        assert(is_typed(parts, i) ==> is_scanned(parts, i, false));
        assert(taken_there(parts, i, s, at as nat, of[i]));
        let head = lemma_piece_to_bits(parts, i, is_closed(parts), s, at as nat, of[i], tail);
        head + tail
    }
}

/// (none): where the bits find nothing there is no match.
pub(in crate::kql) proof fn lemma_none(parts: Seq<Piece>, s: Text)
    requires
        parts.len() > 0,
        all_scannable(parts),
    ensures
        none_claim(parts, s),
{
    if has_match(s, parts, false) {
        let (pre, of) = choose|p: Text, o: Seq<Text>| #[trigger] is_match(s, parts, false, p, o);
        let r = if is_sought(parts) || pre.len() == 0 {
            lemma_match_at_start(parts, s, pre, of)
        } else {
            lemma_match_within(parts, s, pre, of)
        };
        assert(reaches(scan_bits(parts), is_closed(parts), s, 0, r));
    }
}

/// A match with nothing before it that the first piece takes is one that the bits reach.
proof fn lemma_match_at_start(parts: Seq<Piece>, s: Text, pre: Text, of: Seq<Text>) -> (r: Seq<
    Text,
>)
    requires
        parts.len() > 0,
        all_scannable(parts),
        is_match(s, parts, false, pre, of),
        is_sought(parts) || pre.len() == 0,
    ensures
        reaches(scan_bits(parts), is_closed(parts), s, 0, r),
{
    let closed = is_closed(parts);
    let all = pre + of.flatten();
    assert(of.take(0) =~= Seq::empty());
    assert(of.take(0).flatten() =~= Seq::empty());
    assert(starts_at(pre, of, 0) == pre.len());
    let tail = lemma_rest_to_bits(parts, s, pre, of, 0);
    if is_sought(parts) {
        assert(pre =~= s.subrange(0, pre.len() as int)) by {
            assert(pre =~= all.take(pre.len() as int));
        }
        lemma_cons(Bit::Any, bits_from(parts, 0), closed, s, 0, pre, tail);
        seq![pre] + tail
    } else {
        tail
    }
}

/// What stands before the match is the first piece's, which is no typed column.
proof fn lemma_match_within(parts: Seq<Piece>, s: Text, pre: Text, of: Seq<Text>) -> (r: Seq<Text>)
    requires
        parts.len() > 0,
        all_scannable(parts),
        is_match(s, parts, false, pre, of),
        !is_sought(parts),
        pre.len() > 0,
    ensures
        reaches(scan_bits(parts), is_closed(parts), s, 0, r),
{
    let all = pre + of.flatten();
    assert(!is_scanned(parts, 0, false));
    assert(!is_typed(parts, 0));
    let tail = lemma_rest_to_bits(parts, s, pre, of, 1);
    let joined = pre + of[0];
    assert(of.take(1) =~= seq![of[0]]);
    lemma_one_text(of[0]);
    assert(starts_at(pre, of, 1) == joined.len());
    assert(of =~= seq![of[0]] + of.skip(1));
    lemma_joins(seq![of[0]], of.skip(1));
    assert(all =~= joined + of.skip(1).flatten());
    assert(joined =~= all.take(joined.len() as int));
    assert(joined =~= s.subrange(0, joined.len() as int));
    assert(!(parts[0] is Text));
    assert(allowed_there(parts, 0, of[0]));
    lemma_allowed_longer(parts, pre, of[0]);
    assert(taken_there(parts, 0, s, 0, joined));
    let head = lemma_piece_to_bits(parts, 0, is_closed(parts), s, 0, joined, tail);
    head + tail
}

/// What the first piece may take it may take with more before it.
proof fn lemma_allowed_longer(parts: Seq<Piece>, pre: Text, of: Text)
    requires
        parts.len() > 0,
        !(parts[0] is Text),
        !is_typed(parts, 0),
        allowed_there(parts, 0, of),
    ensures
        allowed_there(parts, 0, pre + of),
{
    let joined = pre + of;
    if has_no_space_character(of) {
        let k = choose|k: int| 0 <= k < of.len() && #[trigger] of[k] != ' ';
        assert(joined[pre.len() + k] == of[k]);
    }
    if ends_in_no_space_character(of) {
        assert(joined.last() == of.last());
    }
}

// ------------------------------------------------------------------ plain tokens scan
proof fn lemma_digits_bound(s: Text)
    requires
        forall|k: int| 0 <= k < s.len() ==> is_decimal_digit(#[trigger] s[k]),
    ensures
        digits_value(s) < ten_to(s.len()),
    decreases s.len(),
{
    reveal_with_fuel(ten_to, 2);
    if s.len() > 0 {
        let t = s.drop_last();
        assert forall|k: int| 0 <= k < t.len() implies is_decimal_digit(#[trigger] t[k]) by {
            assert(t[k] == s[k]);
        }
        lemma_digits_bound(t);
        assert(is_decimal_digit(s[s.len() - 1]));
    }
}

proof fn lemma_ten_grows(a: nat, b: nat)
    requires
        a <= b,
    ensures
        ten_to(a) <= ten_to(b),
    decreases b,
{
    reveal_with_fuel(ten_to, 2);
    if a < b {
        lemma_ten_grows(a, (b - 1) as nat);
        lemma_ten_positive((b - 1) as nat);
    }
}

proof fn lemma_ten_positive(a: nat)
    ensures
        ten_to(a) > 0,
    decreases a,
{
    reveal_with_fuel(ten_to, 2);
    if a > 0 {
        lemma_ten_positive((a - 1) as nat);
    }
}

proof fn lemma_leading(s: Text)
    requires
        forall|k: int| 0 <= k < s.len() ==> is_decimal_digit(#[trigger] s[k]),
    ensures
        leading(s) == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(is_decimal_digit(s[0]));
        let t = s.skip(1);
        assert forall|k: int| 0 <= k < t.len() implies is_decimal_digit(#[trigger] t[k]) by {
            assert(t[k] == s[k + 1]);
        }
        lemma_leading(t);
    }
}

proof fn lemma_plain_number(t: Text, most: int) -> (n: int)
    requires
        plain_whole(t, most),
        0 <= most <= 18,
    ensures
        read_number(t) == Some(Value::Int(n)),
        -ten_to(most as nat) < n < ten_to(most as nat),
        -0x8000_0000_0000_0000 <= n <= 0x7fff_ffff_ffff_ffff,
{
    let u = without_sign(t);
    assert(unsigned(t) == u);
    lemma_leading(u);
    lemma_digits_bound(u);
    lemma_ten_grows(u.len(), most as nat);
    lemma_ten_grows(most as nat, 18);
    assert(ten_to(18) == 1_000_000_000_000_000_000) by {
        reveal_with_fuel(ten_to, 19);
    }
    assert(u.skip(u.len() as int) =~= Seq::empty());
    assert(is_number(t));
    if t[0] == '-' {
        -(digits_value(u) as int)
    } else {
        digits_value(u) as int
    }
}

/// A plain `long`, `int` or `bool` reads.
pub(in crate::kql) proof fn lemma_plain_scans(ty: Type, t: Text)
    requires
        ty == Type::Long || ty == Type::Int || ty == Type::Bool,
        plain(ty, t),
    ensures
        scans(ty, t),
{
    reveal_strlit("true");
    reveal_strlit("false");
    if ty == Type::Bool && (fold(Case::Ascii, t) == "true"@ || fold(Case::Ascii, t) == "false"@) {
        assert(fold(Case::Ascii, t).len() == t.len());
        assert(!digit_run(without_sign(t))) by {
            let u = without_sign(t);
            let k = t.len() - u.len();
            assert(fold(Case::Ascii, t)[k] == opentide_semantics::text::ascii_lower(t[k]));
            if u.len() > 0 {
                assert(u[0] == t[k]);
                assert(!is_decimal_digit(u[0]));
            }
        }
    } else {
        let most: int = if ty == Type::Int {
            9
        } else {
            18
        };
        let n = lemma_plain_number(t, most);
        assert(ten_to(9) == 1_000_000_000) by {
            reveal_with_fuel(ten_to, 10);
        }
        if ty == Type::Bool {
            assert(fold(Case::Ascii, t).len() == t.len());
            let u = without_sign(t);
            let k = t.len() - u.len();
            assert(u[0] == t[k]);
            assert(is_decimal_digit(u[0]));
            assert(fold(Case::Ascii, t)[k] == opentide_semantics::text::ascii_lower(t[k]));
        }
    }
}

// ------------------------------------------------------------------ splits of some bits
/// What stands behind the first `j` parts of a split is a split of the bits behind them.
proof fn lemma_behind(bits: Seq<Bit>, closed: bool, s: Text, at: nat, o: Seq<Text>, j: int)
    requires
        reaches(bits, closed, s, at, o),
        0 <= j <= bits.len(),
    ensures
        reaches(bits.skip(j), closed, s, at + o.take(j).flatten().len(), o.skip(j)),
    decreases j,
{
    if j == 0 {
        assert(bits.skip(0) =~= bits);
        assert(o.skip(0) =~= o);
        assert(o.take(0) =~= Seq::empty());
        assert(o.take(0).flatten() =~= Seq::empty());
    } else {
        let n = o[0].len();
        lemma_behind(bits.skip(1), closed, s, at + n, o.skip(1), j - 1);
        assert(bits.skip(1).skip(j - 1) =~= bits.skip(j));
        assert(o.skip(1).skip(j - 1) =~= o.skip(j));
        assert(o.take(j) =~= seq![o[0]] + o.skip(1).take(j - 1));
        lemma_joins(seq![o[0]], o.skip(1).take(j - 1));
        lemma_one_text(o[0]);
    }
}

/// And another split of those may stand there.
proof fn lemma_splice(
    bits: Seq<Bit>,
    closed: bool,
    s: Text,
    at: nat,
    o: Seq<Text>,
    j: int,
    tail: Seq<Text>,
)
    requires
        reaches(bits, closed, s, at, o),
        0 <= j <= bits.len(),
        reaches(bits.skip(j), closed, s, at + o.take(j).flatten().len(), tail),
    ensures
        reaches(bits, closed, s, at, o.take(j) + tail),
    decreases j,
{
    let all = o.take(j) + tail;
    if j == 0 {
        assert(bits.skip(0) =~= bits);
        assert(o.take(0) =~= Seq::empty());
        assert(o.take(0).flatten() =~= Seq::empty());
        assert(all =~= tail);
    } else {
        let n = o[0].len();
        assert(o.take(j) =~= seq![o[0]] + o.skip(1).take(j - 1));
        lemma_joins(seq![o[0]], o.skip(1).take(j - 1));
        lemma_one_text(o[0]);
        assert(bits.skip(1).skip(j - 1) =~= bits.skip(j));
        lemma_splice(bits.skip(1), closed, s, at + n, o.skip(1), j - 1, tail);
        assert(all.skip(1) =~= o.skip(1).take(j - 1) + tail);
        assert(all[0] == o[0]);
    }
}

proof fn lemma_sooner_behind(bits: Seq<Bit>, a: Seq<Text>, b: Seq<Text>, j: int)
    requires
        0 <= j <= bits.len(),
        j <= a.len(),
        j <= b.len(),
        forall|k: int| 0 <= k < j ==> (#[trigger] a[k]).len() == b[k].len(),
        sooner(bits.skip(j), a.skip(j), b.skip(j)),
    ensures
        sooner(bits, a, b),
    decreases j,
{
    if j == 0 {
        assert(bits.skip(0) =~= bits);
        assert(a.skip(0) =~= a);
        assert(b.skip(0) =~= b);
    } else {
        assert(bits.skip(1).skip(j - 1) =~= bits.skip(j));
        assert(a.skip(1).skip(j - 1) =~= a.skip(j));
        assert(b.skip(1).skip(j - 1) =~= b.skip(j));
        assert forall|k: int| 0 <= k < j - 1 implies (#[trigger] a.skip(1)[k]).len() == b.skip(
            1,
        )[k].len() by {
            assert(a[k + 1].len() == b[k + 1].len());
        }
        lemma_sooner_behind(bits.skip(1), a.skip(1), b.skip(1), j - 1);
        assert(a[0].len() == b[0].len());
    }
}

/// The bits of the pieces from `i` on are those behind the parts of the pieces before.
pub(in crate::kql) proof fn lemma_off(parts: Seq<Piece>, i: int)
    requires
        0 <= i <= parts.len(),
    ensures
        0 <= off(parts, i) <= scan_bits(parts).len(),
        scan_bits(parts).skip(off(parts, i)) == bits_from(parts, i),
    decreases i,
{
    if i == 0 {
        if is_sought(parts) {
            assert(scan_bits(parts).skip(1) =~= bits_from(parts, 0));
        } else {
            assert(scan_bits(parts).skip(0) =~= bits_from(parts, 0));
        }
    } else {
        lemma_off(parts, i - 1);
        let w = piece_bits(parts, i - 1).len() as int;
        assert(bits_from(parts, i - 1) == piece_bits(parts, i - 1) + bits_from(parts, i));
        assert(scan_bits(parts).skip(off(parts, i)) =~= scan_bits(parts).skip(
            off(parts, i - 1),
        ).skip(w));
        assert(bits_from(parts, i - 1).skip(w) =~= bits_from(parts, i));
    }
}

// ------------------------------------------------------------------ from bits to pieces
spec fn blank_of(parts: Seq<Piece>, i: int, r: Seq<Text>) -> Text {
    if has_blank(parts, i) {
        r[0]
    } else {
        Seq::empty()
    }
}

/// Where among a typed column's parts its token is.
spec fn token_part(parts: Seq<Piece>, i: int) -> int {
    if has_blank(parts, i) {
        1
    } else {
        0
    }
}

spec fn gap_of(parts: Seq<Piece>, i: int, r: Seq<Text>) -> Text {
    if has_gap(parts, i) {
        r[token_part(parts, i) + 1]
    } else {
        Seq::empty()
    }
}

/// What the parts of a typed column are.
spec fn typed_parts(parts: Seq<Piece>, i: int, r: Seq<Text>) -> bool {
    let (w1, tok, w2) = (blank_of(parts, i, r), r[token_part(parts, i)], gap_of(parts, i, r));
    &&& r.take(piece_bits(parts, i).len() as int).flatten() == w1 + tok + w2
    &&& white_alone(w1)
    &&& white_alone(w2)
    &&& texts_from(parts, i + 1) == seq![' '] ==> forall|k: int|
        0 <= k < w2.len() ==> #[trigger] w2[k] != ' '
}

proof fn lemma_uncons(bits: Seq<Bit>, closed: bool, s: Text, at: nat, r: Seq<Text>)
    requires
        bits.len() > 0,
        reaches(bits, closed, s, at, r),
    ensures
        r.len() == bits.len(),
        at + r[0].len() <= s.len(),
        r[0] == s.subrange(at as int, (at + r[0].len()) as int),
        bits[0] matches Bit::Letters(t) ==> r[0] == t,
        meets(bits[0], r[0]),
        reaches(bits.skip(1), closed, s, at + r[0].len(), r.skip(1)),
{
}

proof fn lemma_typed_from_bits(
    parts: Seq<Piece>,
    i: int,
    closed: bool,
    s: Text,
    at: nat,
    r: Seq<Text>,
)
    requires
        is_typed(parts, i),
        reaches(bits_from(parts, i), closed, s, at, r),
    ensures
        ({
            let w = piece_bits(parts, i).len() as int;
            let text = r.take(w).flatten();
            &&& token_part(parts, i) < w <= r.len()
            &&& at + text.len() <= s.len()
            &&& text == s.subrange(at as int, (at + text.len()) as int)
            &&& reaches(bits_from(parts, i + 1), closed, s, at + text.len(), r.skip(w))
            &&& typed_parts(parts, i, r)
        }),
{
    hide(is_token);
    hide(texts_from);
    let w = piece_bits(parts, i).len() as int;
    let bits = bits_from(parts, i);
    assert(bits == piece_bits(parts, i) + bits_from(parts, i + 1));
    assert(bits.skip(w) =~= bits_from(parts, i + 1));
    lemma_behind(bits, closed, s, at, r, w);
    let text = r.take(w).flatten();
    let k = token_part(parts, i);
    let (w1, tok, w2) = (blank_of(parts, i, r), r[k], gap_of(parts, i, r));
    let p1 = at + w1.len();
    if has_blank(parts, i) {
        assert(bits[0] == Bit::Blank);
        lemma_uncons(bits, closed, s, at, r);
    }
    lemma_behind(bits, closed, s, at, r, k);
    assert(r.take(k).flatten() =~= w1) by {
        if k == 1 {
            assert(r.take(1) =~= seq![w1]);
            lemma_one_text(w1);
        } else {
            assert(r.take(0) =~= Seq::empty());
        }
    }
    assert(bits.skip(k)[0] == piece_bits(parts, i)[k]);
    lemma_uncons(bits.skip(k), closed, s, p1 as nat, r.skip(k));
    assert(r.skip(k)[0] == tok);
    assert(r.skip(k).skip(1) =~= r.skip(k + 1));
    assert(bits.skip(k).skip(1) =~= bits.skip(k + 1));
    let p2 = p1 + tok.len();
    if has_gap(parts, i) {
        assert(bits.skip(k + 1)[0] == piece_bits(parts, i)[k + 1]);
        lemma_uncons(bits.skip(k + 1), closed, s, p2 as nat, r.skip(k + 1));
        assert(r.skip(k + 1)[0] == w2);
        assert(r.take(w) =~= r.take(k) + seq![tok] + seq![w2]);
        lemma_joins(r.take(k) + seq![tok], seq![w2]);
        lemma_one_text(w2);
    } else {
        assert(r.take(w) =~= r.take(k) + seq![tok]);
        assert(w1 + tok + w2 =~= w1 + tok);
    }
    lemma_joins(r.take(k), seq![tok]);
    lemma_one_text(tok);
    assert(text =~= w1 + tok + w2);
    assert(text =~= s.subrange(at as int, (at + text.len()) as int));
}

proof fn lemma_meets_held(parts: Seq<Piece>, i: int, of: Text)
    requires
        all_scannable(parts),
        0 <= i < parts.len(),
        !is_typed(parts, i),
        !(parts[i] is Text),
        meets(piece_bits(parts, i)[0], of),
    ensures
        allowed_there(parts, i, of),
{
    assert(parts[i] is Skip || parts[i] is Column);
    if opentide_semantics::lazy::has_solid(of) {
        let k = choose|k: int| 0 <= k < of.len() && #[trigger] of[k] != ' ';
        assert(has_no_space_character(of));
    }
    assert(opentide_semantics::lazy::ends_solid(of) == ends_in_no_space_character(of));
}

proof fn lemma_piece_from_bits(
    parts: Seq<Piece>,
    i: int,
    closed: bool,
    s: Text,
    at: nat,
    r: Seq<Text>,
)
    requires
        all_scannable(parts),
        0 <= i < parts.len(),
        reaches(bits_from(parts, i), closed, s, at, r),
    ensures
        ({
            let w = piece_bits(parts, i).len() as int;
            let text = r.take(w).flatten();
            &&& w <= r.len()
            &&& at + text.len() <= s.len()
            &&& text == s.subrange(at as int, (at + text.len()) as int)
            &&& reaches(bits_from(parts, i + 1), closed, s, at + text.len(), r.skip(w))
            &&& match parts[i] {
                Piece::Text(t) => text == t@,
                _ => allowed_there(parts, i, text),
            }
        }),
{
    if is_typed(parts, i) {
        lemma_typed_from_bits(parts, i, closed, s, at, r);
    } else {
        let bits = bits_from(parts, i);
        assert(piece_bits(parts, i).len() == 1);
        assert(bits == piece_bits(parts, i) + bits_from(parts, i + 1));
        assert(bits[0] == piece_bits(parts, i)[0]);
        assert(bits.skip(1) =~= bits_from(parts, i + 1));
        lemma_uncons(bits, closed, s, at, r);
        assert(r.take(1) =~= seq![r[0]]);
        lemma_one_text(r[0]);
        if !(parts[i] is Text) {
            lemma_meets_held(parts, i, r[0]);
        }
    }
}

/// Where the piece at `i` of a split of the bits starts, and what is before it.
proof fn lemma_at(parts: Seq<Piece>, s: Text, o: Seq<Text>, i: int)
    requires
        all_scannable(parts),
        reaches(scan_bits(parts), is_closed(parts), s, 0, o),
        0 <= i <= parts.len(),
    ensures
        ({
            let at = starts_at(pre_of(parts, o), pieces(parts, o), i);
            &&& 0 <= off(parts, i) <= o.len()
            &&& 0 <= at <= s.len()
            &&& o.take(off(parts, i)).flatten().len() == at
            &&& reaches(bits_from(parts, i), is_closed(parts), s, at as nat, o.skip(off(parts, i)))
            &&& pre_of(parts, o) + pieces(parts, o).take(i).flatten() == s.take(at)
        }),
    decreases i,
{
    let (pre, q, closed) = (pre_of(parts, o), pieces(parts, o), is_closed(parts));
    let bits = scan_bits(parts);
    lemma_off(parts, i);
    lemma_behind(bits, closed, s, 0, o, off(parts, i));
    if i == 0 {
        assert(q.take(0) =~= Seq::empty());
        assert(q.take(0).flatten() =~= Seq::empty());
        if is_sought(parts) {
            lemma_uncons(bits, closed, s, 0, o);
            assert(o.take(1) =~= seq![o[0]]);
            lemma_one_text(o[0]);
        } else {
            assert(o.take(0) =~= Seq::empty());
            assert(o.take(0).flatten() =~= Seq::empty());
        }
        assert(pre + q.take(0).flatten() =~= s.take(pre.len() as int));
    } else {
        let m = i - 1;
        lemma_at(parts, s, o, m);
        let at = starts_at(pre, q, m);
        let r = o.skip(off(parts, m));
        let w = piece_bits(parts, m).len() as int;
        lemma_piece_from_bits(parts, m, closed, s, at as nat, r);
        assert(o.subrange(off(parts, m), off(parts, m) + w) =~= r.take(w));
        assert(q[m] == r.take(w).flatten());
        assert(q.take(i) =~= q.take(m) + seq![q[m]]);
        lemma_joins(q.take(m), seq![q[m]]);
        lemma_one_text(q[m]);
        assert(starts_at(pre, q, i) == at + q[m].len());
        assert(o.take(off(parts, i)) =~= o.take(off(parts, m)) + r.take(w));
        lemma_joins(o.take(off(parts, m)), r.take(w));
        assert(r.skip(w) =~= o.skip(off(parts, i)));
        assert(pre + q.take(i).flatten() =~= (pre + q.take(m).flatten()) + q[m]);
        assert(s.take(at + q[m].len()) =~= s.take(at) + s.subrange(at, at + q[m].len()));
    }
}

// ------------------------------------------------------------------ the longest token
/// The premises of (one) that do not speak of the tokens.
spec fn premises(parts: Seq<Piece>, s: Text, o: Seq<Text>) -> bool {
    &&& parts.len() > 0
    &&& all_scannable(parts)
    &&& apart(parts)
    &&& none_open(parts)
    &&& token_blind()
    &&& is_first(scan_bits(parts), is_closed(parts), s, 0, o)
}

pub(in crate::kql) open spec fn type_of_piece(parts: Seq<Piece>, i: int) -> Type {
    match parts[i] {
        Piece::Column(_, ty, _) => ty,
        _ => Type::Str,
    }
}

spec fn text_of_piece(parts: Seq<Piece>, i: int) -> Text {
    match parts[i] {
        Piece::Text(t) => t@,
        _ => Seq::empty(),
    }
}

/// Behind a typed column's token, where a token character follows, the pieces behind it
/// can as well start at the end of a run of such characters.
proof fn lemma_behind_longer(
    parts: Seq<Piece>,
    i: int,
    closed: bool,
    s: Text,
    p: int,
    e: int,
    next: Seq<Text>,
) -> (r: Seq<Text>)
    requires
        closed == is_closed(parts),
        apart(parts),
        none_open(parts),
        all_scannable(parts),
        is_typed(parts, i),
        0 <= p < e <= s.len(),
        forall|k: int| p <= k < e ==> token_char(#[trigger] s[k]),
        reaches(bits_from(parts, i + 1), closed, s, p as nat, next),
    ensures
        reaches(bits_from(parts, i + 1), closed, s, e as nat, r),
{
    assert(token_char(s[p]));
    let after = bits_from(parts, i + 1);
    if i + 1 == parts.len() {
        assert(parts.last() == parts[i]);
        assert(!may_stop(parts));
        assert(after =~= Seq::empty());
        assert(false);
    }
    assert(after == piece_bits(parts, i + 1) + bits_from(parts, i + 2));
    assert(after[0] == piece_bits(parts, i + 1)[0]);
    assert(after.skip(1) =~= bits_from(parts, i + 2));
    lemma_uncons(after, closed, s, p as nat, next);
    if parts[i + 1] is Text {
        let t = text_of_piece(parts, i + 1);
        assert(t.len() > 0);
        assert(next[0] == t);
        assert(next[0][0] == s[p]);
        assert(behind(parts, i)[0] == t[0]) by {
            assert(texts_from(parts, i + 1) == t + texts_from(parts, i + 2));
        }
        assert(is_open(parts, i));
        assert(false);
    }
    assert(parts[i + 1] is Skip);
    let x = next[0];
    let q = p + x.len();
    if i + 2 < parts.len() {
        assert(parts[i + 2] is Text);
        let t = text_of_piece(parts, i + 2);
        assert(t.len() > 0);
        let behind2 = bits_from(parts, i + 2);
        assert(behind2 == piece_bits(parts, i + 2) + bits_from(parts, i + 3));
        assert(behind2[0] == Bit::Letters(t));
        lemma_uncons(behind2, closed, s, q as nat, next.skip(1));
        assert(next.skip(1)[0] == t);
        assert(next.skip(1)[0][0] == s[q]);
        assert(behind(parts, i)[0] == t[0]) by {
            assert(texts_from(parts, i + 2) == t + texts_from(parts, i + 3));
        }
        assert(!token_char(t[0]));
        if e > q {
            assert(token_char(s[q]));
            assert(false);
        }
    } else {
        assert(parts.last() == parts[i + 1]);
        assert(may_stop(parts));
        assert(bits_from(parts, i + 2) =~= Seq::empty());
    }
    let y = s.subrange(
        e,
        if e <= q {
            q
        } else {
            e
        },
    );
    assert(reaches(bits_from(parts, i + 2), closed, s, (e + y.len()) as nat, next.skip(1)));
    lemma_cons(Bit::Any, bits_from(parts, i + 2), closed, s, e as nat, y, next.skip(1));
    assert(after =~= seq![Bit::Any] + bits_from(parts, i + 2));
    seq![y] + next.skip(1)
}

/// The first split leaves no longer token where a token character follows its own.
proof fn lemma_no_longer(parts: Seq<Piece>, s: Text, o: Seq<Text>, i: int, e: int)
    requires
        premises(parts, s, o),
        is_typed(parts, i),
        ({
            let at = starts_at(pre_of(parts, o), pieces(parts, o), i);
            let r = o.skip(off(parts, i));
            let from = at + blank_of(parts, i, r).len();
            let p = from + r[token_part(parts, i)].len();
            &&& p < s.len()
            &&& token_char(s[p])
            &&& p < e <= s.len()
            &&& written_as(type_of_piece(parts, i), s.subrange(from, e))
        }),
    ensures
        false,
{
    hide(written_as);
    hide(is_token);
    let closed = is_closed(parts);
    let bits = scan_bits(parts);
    let ty = type_of_piece(parts, i);
    lemma_at(parts, s, o, i);
    let at = starts_at(pre_of(parts, o), pieces(parts, o), i);
    let j0 = off(parts, i);
    let r = o.skip(j0);
    let k = token_part(parts, i);
    let w = piece_bits(parts, i).len() as int;
    lemma_typed_from_bits(parts, i, closed, s, at as nat, r);
    let (w1, tok, w2) = (blank_of(parts, i, r), r[k], gap_of(parts, i, r));
    let text = r.take(w).flatten();
    let from = at + w1.len();
    let p = from + tok.len();
    let long = s.subrange(from, e);
    // No gap: a token character is no white space.
    if w2.len() > 0 {
        assert(text[w1.len() + tok.len() as int] == w2[0]);
        assert(w2[0] == s[p]);
        assert(unicode_space(w2[0]));
        assert(false);
    }
    assert(at + text.len() == p);
    assert forall|m: int| p <= m < e implies token_char(#[trigger] s[m]) by {
        assert(long[m - from] == s[m]);
        lemma_token_chars(ty, long, m - from);
    }
    let next = r.skip(w);
    let behind_any = lemma_behind_longer(parts, i, closed, s, p, e, next);
    let after = bits_from(parts, i + 1);
    assert(has_gap(parts, i));
    let gap = piece_bits(parts, i)[k + 1];
    assert(gap is Gap);
    let empty = Seq::<char>::empty();
    assert(empty =~= s.subrange(e, e));
    assert(meets(gap, empty));
    lemma_cons(gap, after, closed, s, e as nat, empty, behind_any);
    let token = piece_bits(parts, i)[k];
    assert(token == Bit::Token(kind_of(ty)));
    lemma_written_is_token(ty, long);
    assert(meets(token, long)) by {
        reveal(is_token);
    }
    lemma_cons(token, seq![gap] + after, closed, s, from as nat, long, seq![empty] + behind_any);
    let tail = seq![long] + (seq![empty] + behind_any);
    let j = j0 + k;
    let mine = bits_from(parts, i);
    assert(mine == piece_bits(parts, i) + after);
    lemma_off(parts, i);
    assert(bits.skip(j) =~= mine.skip(k));
    assert(mine.skip(k) =~= seq![token] + (seq![gap] + after));
    assert(o.take(j) =~= o.take(j0) + r.take(k));
    lemma_joins(o.take(j0), r.take(k));
    assert(r.take(k).flatten() =~= w1) by {
        if k == 1 {
            assert(r.take(1) =~= seq![w1]);
            lemma_one_text(w1);
        } else {
            assert(r.take(0) =~= Seq::empty());
        }
    }
    lemma_splice(bits, closed, s, 0, o, j, tail);
    let other = o.take(j) + tail;
    assert(other.skip(j) =~= tail);
    assert(o.skip(j)[0] == tok);
    assert(bits.skip(j)[0] == token);
    assert(sooner(bits.skip(j), other.skip(j), o.skip(j)));
    lemma_sooner_behind(bits, other, o, j);
    assert(false);
}

proof fn lemma_written_some(ty: Type, t: Text)
    requires
        written_as(ty, t),
    ensures
        t.len() > 0,
{
    reveal_strlit("true");
    reveal_strlit("false");
    reveal_strlit("inf");
    reveal_strlit("nan");
    if t.len() == 0 {
        assert(without_sign(t) =~= t);
        assert(fold(Case::Ascii, t).len() == 0);
        assert(!mantissa_written(t));
        assert forall|at: int| 0 <= at <= t.len() implies !mantissa_written(
            #[trigger] t.take(at),
        ) by {
            assert(t.take(at) =~= t);
        }
    }
}

/// The token of the first split is the longest start that scans.
proof fn lemma_first_token(parts: Seq<Piece>, s: Text, o: Seq<Text>, i: int) -> (r: (int, int))
    requires
        premises(parts, s, o),
        is_typed(parts, i),
        scans(type_of_piece(parts, i), token_of(parts, o, i)),
    ensures
        ({
            let at = starts_at(pre_of(parts, o), pieces(parts, o), i);
            let of = pieces(parts, o)[i];
            &&& token_at(parts, i, s.skip(at), of, r.0, r.1)
            &&& of.subrange(r.0, r.1) == token_of(parts, o, i)
        }),
{
    hide(reaches);
    hide(is_token);
    hide(scans);
    hide(texts_from);
    let closed = is_closed(parts);
    let ty = type_of_piece(parts, i);
    lemma_at(parts, s, o, i);
    let at = starts_at(pre_of(parts, o), pieces(parts, o), i);
    let j0 = off(parts, i);
    let rr = o.skip(j0);
    let k = token_part(parts, i);
    let w = piece_bits(parts, i).len() as int;
    lemma_typed_from_bits(parts, i, closed, s, at as nat, rr);
    let (w1, tok, w2) = (blank_of(parts, i, rr), rr[k], gap_of(parts, i, rr));
    let of = pieces(parts, o)[i];
    assert(o.subrange(j0, j0 + w) =~= rr.take(w));
    assert(of == rr.take(w).flatten());
    assert(tok == token_of(parts, o, i));
    let a = w1.len() as int;
    let b = a + tok.len();
    let rest = s.skip(at);
    assert(of =~= rest.take(of.len() as int));
    assert(of.take(a) =~= w1);
    assert(of.subrange(a, b) =~= tok);
    assert(of.skip(b) =~= w2);
    assert forall|n: int| b < n <= rest.len() implies !scans(
        ty,
        #[trigger] rest.subrange(a, n),
    ) by {
        if token_char(s[at + b]) {
            if scans(ty, rest.subrange(a, n)) {
                assert(rest.subrange(a, n) =~= s.subrange(at + a, at + n));
                assert(written_as(ty, s.subrange(at + a, at + n))) by {
                    reveal(scans);
                }
                lemma_no_longer(parts, s, o, i, at + n);
            }
        } else {
            assert(rest[b] == s[at + b]);
            lemma_longest(ty, rest, a, b);
        }
    }
    if texts_from(parts, i + 1) == seq![' '] {
        assert forall|m: int| b <= m < of.len() implies #[trigger] of[m] != ' ' by {
            assert(of[m] == w2[m - b]);
        }
    }
    (a, b)
}

// ------------------------------------------------------------------ the pieces of the first split
proof fn lemma_trim_front(w: Text, t: Text)
    requires
        white_alone(w),
        t.len() > 0,
        !unicode_space(t[0]),
    ensures
        trimmed_front(w + t) == t,
    decreases w.len(),
{
    if w.len() == 0 {
        assert(w + t =~= t);
    } else {
        assert(unicode_space(w[0]));
        assert((w + t).skip(1) =~= w.skip(1) + t);
        assert forall|k: int| 0 <= k < w.skip(1).len() implies unicode_space(
            #[trigger] w.skip(1)[k],
        ) by {
            assert(w.skip(1)[k] == w[k + 1]);
        }
        lemma_trim_front(w.skip(1), t);
    }
}

proof fn lemma_trim_back(t: Text, w: Text)
    requires
        white_alone(w),
        t.len() > 0,
        !unicode_space(t.last()),
    ensures
        trimmed_back(t + w) == t,
    decreases w.len(),
{
    if w.len() == 0 {
        assert(t + w =~= t);
    } else {
        assert(unicode_space(w[w.len() - 1]));
        assert((t + w).drop_last() =~= t + w.drop_last());
        assert forall|k: int| 0 <= k < w.drop_last().len() implies unicode_space(
            #[trigger] w.drop_last()[k],
        ) by {
            assert(w.drop_last()[k] == w[k]);
        }
        lemma_trim_back(t, w.drop_last());
    }
}

/// A token that is written does not begin or end with white space.
proof fn lemma_token_ends(ty: Type, t: Text)
    requires
        token_blind(),
        written_as(ty, t),
    ensures
        t.len() > 0,
        !unicode_space(t[0]),
        !unicode_space(t.last()),
{
    lemma_written_some(ty, t);
    lemma_token_chars(ty, t, 0);
    lemma_token_chars(ty, t, t.len() - 1);
    assert(token_char(t[0]));
    assert(token_char(t[t.len() - 1]));
}

/// The pieces of the first split are a split that the meaning allows.
proof fn lemma_end(closed: bool, s: Text, at: nat, o: Seq<Text>)
    requires
        reaches(Seq::<Bit>::empty(), closed, s, at, o),
    ensures
        closed ==> at == s.len(),
{
}

proof fn lemma_piece_trimmed(parts: Seq<Piece>, s: Text, o: Seq<Text>, i: int)
    requires
        premises(parts, s, o),
        is_typed(parts, i),
        scans(type_of_piece(parts, i), token_of(parts, o, i)),
    ensures
        trimmed_back(trimmed_front(pieces(parts, o)[i])) == token_of(parts, o, i),
{
    let q = pieces(parts, o);
    let ty = type_of_piece(parts, i);
    let (a, b) = lemma_first_token(parts, s, o, i);
    let of = q[i];
    let tok = of.subrange(a, b);
    assert(written_as(ty, tok));
    lemma_token_ends(ty, tok);
    assert(of =~= of.take(a) + (tok + of.skip(b)));
    assert((tok + of.skip(b))[0] == tok[0]);
    lemma_trim_front(of.take(a), tok + of.skip(b));
    lemma_trim_back(tok, of.skip(b));
}

proof fn lemma_pieces_fit(parts: Seq<Piece>, s: Text, o: Seq<Text>)
    requires
        premises(parts, s, o),
        forall|i: int| #[trigger]
            is_typed(parts, i) ==> scans(type_of_piece(parts, i), token_of(parts, o, i)),
    ensures
        is_split(s, parts, pre_of(parts, o), pieces(parts, o)),
        typed_fit(s, parts, false, pre_of(parts, o), pieces(parts, o)),
        reads(parts, pieces(parts, o), false),
        forall|i: int| #[trigger]
            is_typed(parts, i) ==> trimmed_back(trimmed_front(pieces(parts, o)[i])) == token_of(
                parts,
                o,
                i,
            ),
{
    hide(reaches);
    hide(scans);
    hide(texts_from);
    hide(is_token);
    let (pre, q, closed) = (pre_of(parts, o), pieces(parts, o), is_closed(parts));
    assert(reaches(scan_bits(parts), closed, s, 0, o)) by {
        reveal(reaches);
    }
    lemma_at(parts, s, o, parts.len() as int);
    let end = starts_at(pre, q, parts.len() as int);
    assert(q.take(parts.len() as int) =~= q);
    assert(bits_from(parts, parts.len() as int) =~= Seq::empty());
    lemma_end(closed, s, end as nat, o.skip(off(parts, parts.len() as int)));
    assert(covers_all(may_stop(parts), pre + q.flatten(), s)) by {
        if !may_stop(parts) {
            assert(s.take(end) =~= s);
        }
    }
    assert forall|i: int| 0 <= i < parts.len() implies match #[trigger] parts[i] {
        Piece::Text(t) => q[i] == t@,
        _ => allowed_there(parts, i, q[i]),
    } by {
        lemma_at(parts, s, o, i);
        let at = starts_at(pre, q, i);
        let r = o.skip(off(parts, i));
        let w = piece_bits(parts, i).len() as int;
        lemma_piece_from_bits(parts, i, closed, s, at as nat, r);
        assert(o.subrange(off(parts, i), off(parts, i) + w) =~= r.take(w));
    }
    assert forall|i: int|
        #![trigger is_scanned(parts, i, false)]
        is_scanned(parts, i, false) implies scanned_there(
        parts,
        i,
        s.skip(starts_at(pre, q, i)),
        q[i],
    ) by {
        assert(is_typed(parts, i));
        let r = lemma_first_token(parts, s, o, i);
    }
    assert forall|i: int| #![trigger is_cut(parts, i, false)] !is_cut(parts, i, false) by {}
    if is_scanned(parts, 0, false) {
        assert(!is_sought(parts));
    }
    assert forall|i: int| 0 <= i < parts.len() implies match #[trigger] parts[i] {
        Piece::Column(_, ty, _) => ty == Type::Str || scanned_type(ty),
        _ => true,
    } by {}
    assert forall|i: int| #[trigger] is_typed(parts, i) implies trimmed_back(trimmed_front(q[i]))
        == token_of(parts, o, i) by {
        lemma_piece_trimmed(parts, s, o, i);
    }
}

// ------------------------------------------------------------------ the two orders
proof fn lemma_taken(parts: Seq<Piece>, s: Text, pre: Text, of: Seq<Text>, i: int)
    requires
        is_split(s, parts, pre, of),
        typed_fit(s, parts, false, pre, of),
        0 <= i < parts.len(),
    ensures
        0 <= starts_at(pre, of, i),
        starts_at(pre, of, i + 1) == starts_at(pre, of, i) + of[i].len(),
        taken_there(parts, i, s, starts_at(pre, of, i) as nat, of[i]),
{
    let at = starts_at(pre, of, i);
    let all = pre + of.flatten();
    assert(of.take(i + 1) =~= of.take(i) + seq![of[i]]);
    lemma_joins(of.take(i), seq![of[i]]);
    lemma_one_text(of[i]);
    assert(of =~= of.take(i) + seq![of[i]] + of.skip(i + 1));
    lemma_joins(of.take(i) + seq![of[i]], of.skip(i + 1));
    assert(all =~= pre + of.take(i).flatten() + of[i] + of.skip(i + 1).flatten());
    assert(of[i] =~= all.subrange(at, at + of[i].len()));
    assert(of[i] =~= s.subrange(at, at + of[i].len()));
    assert(is_typed(parts, i) ==> is_scanned(parts, i, false));
}

/// Where the piece at `i` takes less than it does in the first split, what the bits take of
/// it is sooner.
proof fn lemma_sooner_here(
    parts: Seq<Piece>,
    s: Text,
    o: Seq<Text>,
    i: int,
    of: Text,
    head: Seq<Text>,
    tail: Seq<Text>,
)
    requires
        premises(parts, s, o),
        forall|k: int| #[trigger]
            is_typed(parts, k) ==> scans(type_of_piece(parts, k), token_of(parts, o, k)),
        0 <= i < parts.len(),
        of.len() < pieces(parts, o)[i].len(),
        ({
            let at = starts_at(pre_of(parts, o), pieces(parts, o), i);
            &&& !is_typed(parts, i) ==> head == seq![of]
            &&& is_typed(parts, i) ==> exists|c: int, d: int| #[trigger]
                token_at(parts, i, s.skip(at), of, c, d) && head == typed_head(parts, i, of, c, d)
        }),
    ensures
        sooner(bits_from(parts, i), head + tail, o.skip(off(parts, i))),
{
    hide(reaches);
    hide(is_token);
    hide(scans);
    hide(texts_from);
    hide(written_as);
    let (pre, q, closed) = (pre_of(parts, o), pieces(parts, o), is_closed(parts));
    let at = starts_at(pre, q, i);
    lemma_at(parts, s, o, i);
    let j = off(parts, i);
    let rr = o.skip(j);
    let w = piece_bits(parts, i).len() as int;
    let here = head + tail;
    let mybits = bits_from(parts, i);
    lemma_piece_from_bits(parts, i, closed, s, at as nat, rr);
    assert(o.subrange(j, j + w) =~= rr.take(w));
    assert(q[i] == rr.take(w).flatten());
    assert(mybits == piece_bits(parts, i) + bits_from(parts, i + 1));
    assert(mybits[0] == piece_bits(parts, i)[0]);
    if !is_typed(parts, i) {
        assert(w == 1);
        assert(rr.take(1) =~= seq![rr[0]]);
        lemma_one_text(rr[0]);
        assert(here[0] == of);
    } else {
        let ty = type_of_piece(parts, i);
        let rest = s.skip(at);
        let (a, b) = lemma_first_token(parts, s, o, i);
        let (c, d) = choose|c: int, d: int| #[trigger]
            token_at(parts, i, rest, of, c, d) && head == typed_head(parts, i, of, c, d);
        lemma_same_token(parts, i, rest, q[i], of, a, b, c, d);
        lemma_typed_from_bits(parts, i, closed, s, at as nat, rr);
        let k = token_part(parts, i);
        let tok = rr[k];
        assert(tok == token_of(parts, o, i));
        let w1 = blank_of(parts, i, rr);
        assert(q[i] =~= w1 + tok + gap_of(parts, i, rr));
        assert(written_as(ty, q[i].subrange(a, b)) && written_as(ty, tok)) by {
            reveal(scans);
        }
        lemma_where_token(ty, q[i], w1, tok, gap_of(parts, i, rr), a, b);
        assert(has_gap(parts, i));
        assert(here[k] == of.subrange(c, d));
        assert(here[k + 1] == of.skip(d));
        assert(rr[k + 1] == gap_of(parts, i, rr));
        assert forall|m: int| 0 <= m < k + 1 implies (#[trigger] here[m]).len() == rr[m].len() by {
            if m < k {
                assert(here[m] == of.take(c));
            }
        }
        assert(mybits.skip(k + 1)[0] == piece_bits(parts, i)[k + 1]);
        assert(sooner(mybits.skip(k + 1), here.skip(k + 1), rr.skip(k + 1)));
        lemma_sooner_behind(mybits, here, rr, k + 1);
    }
}

/// The token stands behind as much white space in any way of cutting a text.
proof fn lemma_where_token(ty: Type, of: Text, w1: Text, tok: Text, w2: Text, a: int, b: int)
    requires
        token_blind(),
        of == w1 + tok + w2,
        white_alone(w1),
        0 <= a <= b <= of.len(),
        white_alone(of.take(a)),
        written_as(ty, of.subrange(a, b)),
        written_as(ty, tok),
    ensures
        a == w1.len(),
{
    lemma_token_ends(ty, of.subrange(a, b));
    lemma_token_ends(ty, tok);
    assert(of[w1.len() as int] == tok[0]);
    assert(of[a] == of.subrange(a, b)[0]);
    if a < w1.len() {
        assert(of[a] == w1[a]);
    }
    if w1.len() < a {
        assert(of.take(a)[w1.len() as int] == tok[0]);
    }
}

/// A split that begins earlier than the first split of the bits is a split of those that
/// is tried sooner.
proof fn lemma_order_begins(parts: Seq<Piece>, s: Text, o: Seq<Text>, p: Text, x: Seq<Text>)
    requires
        premises(parts, s, o),
        forall|i: int| #[trigger]
            is_typed(parts, i) ==> scans(type_of_piece(parts, i), token_of(parts, o, i)),
        is_split(s, parts, p, x),
        typed_fit(s, parts, false, p, x),
        p.len() < pre_of(parts, o).len(),
    ensures
        false,
{
    hide(reaches);
    hide(is_token);
    hide(scans);
    hide(texts_from);
    hide(written_as);
    hide(typed_fit);
    hide(apart);
    hide(none_open);
    let (pre, q, closed) = (pre_of(parts, o), pieces(parts, o), is_closed(parts));
    let bits = scan_bits(parts);
    lemma_pieces_fit(parts, s, o);
    let theirs = p + x.flatten();
    assert(theirs =~= s.take(theirs.len() as int));
    assert(is_sought(parts));
    assert(p =~= theirs.take(p.len() as int));
    assert(p =~= s.subrange(0, p.len() as int));
    assert(x.take(0) =~= Seq::empty());
    assert(x.take(0).flatten() =~= Seq::empty());
    let tail = lemma_rest_to_bits(parts, s, p, x, 0);
    lemma_cons(Bit::Any, bits_from(parts, 0), closed, s, 0, p, tail);
    let other = seq![p] + tail;
    assert(reaches(bits, closed, s, 0, other));
    lemma_uncons(bits, closed, s, 0, o);
    assert(sooner(bits, other, o));
    assert(false);
}

/// So is one that begins there and has the first piece that differs shorter.
proof fn lemma_order_shorter(
    parts: Seq<Piece>,
    s: Text,
    o: Seq<Text>,
    p: Text,
    x: Seq<Text>,
    i: int,
)
    requires
        premises(parts, s, o),
        forall|i: int| #[trigger]
            is_typed(parts, i) ==> scans(type_of_piece(parts, i), token_of(parts, o, i)),
        is_split(s, parts, p, x),
        typed_fit(s, parts, false, p, x),
        p.len() == pre_of(parts, o).len(),
        0 <= i < x.len(),
        i < parts.len(),
        x[i].len() < pieces(parts, o)[i].len(),
        forall|k: int| 0 <= k < i ==> (#[trigger] x[k]).len() == pieces(parts, o)[k].len(),
    ensures
        false,
{
    hide(reaches);
    hide(is_token);
    hide(scans);
    hide(texts_from);
    hide(written_as);
    hide(typed_fit);
    hide(apart);
    hide(none_open);
    let (pre, q, closed) = (pre_of(parts, o), pieces(parts, o), is_closed(parts));
    let bits = scan_bits(parts);
    lemma_pieces_fit(parts, s, o);
    let mine = pre + q.flatten();
    let theirs = p + x.flatten();
    assert(mine =~= s.take(mine.len() as int));
    assert(theirs =~= s.take(theirs.len() as int));
    assert(p =~= theirs.take(p.len() as int));
    assert(pre =~= mine.take(pre.len() as int));
    assert(p =~= pre);
    lemma_same_start(x, q, i);
    let at = starts_at(pre, q, i);
    assert(starts_at(p, x, i) == at);
    lemma_taken(parts, s, p, x, i);
    let tail = lemma_rest_to_bits(parts, s, p, x, i + 1);
    let head = lemma_piece_to_bits(parts, i, closed, s, at as nat, x[i], tail);
    lemma_at(parts, s, o, i);
    lemma_off(parts, i);
    let j = off(parts, i);
    let rr = o.skip(j);
    let w = piece_bits(parts, i).len() as int;
    lemma_sooner_here(parts, s, o, i, x[i], head, tail);
    let here = head + tail;
    let mybits = bits_from(parts, i);
    assert(bits.skip(j) == mybits);
    lemma_splice(bits, closed, s, 0, o, j, here);
    let other = o.take(j) + here;
    assert(other.skip(j) =~= here);
    lemma_sooner_behind(bits, other, o, j);
    assert(false);
}

/// No split that the meaning allows comes before that of the first split of the bits.
proof fn lemma_order(parts: Seq<Piece>, s: Text, o: Seq<Text>, p: Text, x: Seq<Text>)
    requires
        premises(parts, s, o),
        forall|i: int| #[trigger]
            is_typed(parts, i) ==> scans(type_of_piece(parts, i), token_of(parts, o, i)),
        is_split(s, parts, p, x),
        typed_fit(s, parts, false, p, x),
        before(p, x, pre_of(parts, o), pieces(parts, o)),
    ensures
        false,
{
    hide(typed_fit);
    hide(scans);
    hide(reaches);
    let (pre, q) = (pre_of(parts, o), pieces(parts, o));
    if p.len() < pre.len() {
        lemma_order_begins(parts, s, o, p, x);
    } else {
        let i = choose|i: int|
            0 <= i < x.len() && i < q.len() && (#[trigger] x[i]).len() < q[i].len() && forall|
                k: int,
            |
                0 <= k < i ==> (#[trigger] x[k]).len() == q[k].len();
        lemma_order_shorter(parts, s, o, p, x, i);
    }
}

proof fn lemma_same_start(x: Seq<Text>, q: Seq<Text>, i: int)
    requires
        0 <= i <= x.len(),
        i <= q.len(),
        forall|k: int| 0 <= k < i ==> (#[trigger] x[k]).len() == q[k].len(),
    ensures
        x.take(i).flatten().len() == q.take(i).flatten().len(),
    decreases i,
{
    if i == 0 {
        assert(x.take(0) =~= Seq::empty());
        assert(q.take(0) =~= Seq::empty());
    } else {
        lemma_same_start(x, q, i - 1);
        assert(x.take(i) =~= x.take(i - 1) + seq![x[i - 1]]);
        assert(q.take(i) =~= q.take(i - 1) + seq![q[i - 1]]);
        lemma_joins(x.take(i - 1), seq![x[i - 1]]);
        lemma_joins(q.take(i - 1), seq![q[i - 1]]);
        lemma_one_text(x[i - 1]);
        lemma_one_text(q[i - 1]);
        assert(x[i - 1].len() == q[i - 1].len());
    }
}

/// Two texts that a scanned column may take at one place have their token at one place.
proof fn lemma_same_token(
    parts: Seq<Piece>,
    i: int,
    rest: Text,
    of: Text,
    other: Text,
    a: int,
    b: int,
    c: int,
    d: int,
)
    requires
        token_blind(),
        parts[i] is Column,
        token_at(parts, i, rest, of, a, b),
        token_at(parts, i, rest, other, c, d),
    ensures
        a == c,
        b == d,
{
    let ty = type_of_piece(parts, i);
    let (one, two) = (of.subrange(a, b), other.subrange(c, d));
    assert(written_as(ty, one));
    assert(written_as(ty, two));
    lemma_token_ends(ty, one);
    lemma_token_ends(ty, two);
    assert(one[0] == rest[a]);
    assert(two[0] == rest[c]);
    if a < c {
        assert(other.take(c)[a] == rest[a]);
    }
    if c < a {
        assert(of.take(a)[c] == rest[c]);
    }
    assert(one =~= rest.subrange(a, b));
    assert(two =~= rest.subrange(a, d));
    assert(scans(ty, rest.subrange(a, b)));
    assert(scans(ty, rest.subrange(a, d)));
}

// ------------------------------------------------------------------ (one)
pub(in crate::kql) proof fn lemma_one(parts: Seq<Piece>, s: Text, o: Seq<Text>)
    ensures
        one_claim(parts, s, o),
{
    if premises(parts, s, o) && (forall|i: int| #[trigger]
        is_typed(parts, i) ==> (parts[i] matches Piece::Column(_, ty, _) && plain(
            ty,
            token_of(parts, o, i),
        ) && (ty == Type::Real || ty == Type::Guid ==> scans(ty, token_of(parts, o, i))))) {
        assert forall|i: int| #[trigger] is_typed(parts, i) implies scans(
            type_of_piece(parts, i),
            token_of(parts, o, i),
        ) by {
            let ty = type_of_piece(parts, i);
            if ty == Type::Long || ty == Type::Int || ty == Type::Bool {
                lemma_plain_scans(ty, token_of(parts, o, i));
            }
        }
        let (pre, q) = (pre_of(parts, o), pieces(parts, o));
        lemma_pieces_fit(parts, s, o);
        assert forall|p: Text, x: Seq<Text>|
            #![trigger is_split(s, parts, p, x)]
            is_split(s, parts, p, x) && typed_fit(s, parts, false, p, x) && reads(
                parts,
                x,
                false,
            ) implies !before(p, x, pre, q) by {
            if before(p, x, pre, q) {
                lemma_order(parts, s, o, p, x);
            }
        }
        assert(is_match(s, parts, false, pre, q));
    }
}

/// A plain token scans.
pub(in crate::kql) proof fn lemma_plain_token_scans(parts: Seq<Piece>, o: Seq<Text>, i: int)
    requires
        is_typed(parts, i),
        parts[i] matches Piece::Column(_, ty, _) && plain(ty, token_of(parts, o, i)) && (ty
            == Type::Real || ty == Type::Guid ==> scans(ty, token_of(parts, o, i))),
    ensures
        scans(type_of_piece(parts, i), token_of(parts, o, i)),
{
    let ty = type_of_piece(parts, i);
    if ty == Type::Long || ty == Type::Int || ty == Type::Bool {
        lemma_plain_scans(ty, token_of(parts, o, i));
    }
}

} // verus!
