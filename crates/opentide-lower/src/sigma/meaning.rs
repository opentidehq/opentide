//! What a Sigma rule means, apart from its lowering: the specification's sentences, and the
//! profile's answers (`data/catalogs/sigma/mir/profile.toml`), as definitions.
//!
//! Nothing here speaks of a module, and the lowering is proved to say the same. What Sigma leaves
//! to a product is asked of the environment, under the name of the profile's open value.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Piece, fold, glob};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

verus! {

/// A character of a value, or a wildcard.
pub ghost enum Sym {
    /// This character.
    Is(char),
    /// `*`: "to replace an unbounded length wildcard".
    Any,
    /// `?`: "to replace a single mandatory character".
    One,
}

/// Whether a backslash before a character says that it is a plain one: "if you want to express a
/// plain wildcard `*` or `?`", and "backslashes before a wildcard".
pub open spec fn escapable(c: char) -> bool {
    c == '*' || c == '?' || c == '\\'
}

/// A value as a rule writes it: "plain backslash not followed by a wildcard can be expressed as
/// single `\`".
pub open spec fn written(text: Text) -> Seq<Sym>
    decreases text.len(),
{
    if text.len() == 0 {
        Seq::empty()
    } else if text[0] == '\\' && text.len() > 1 && escapable(text[1]) {
        seq![Sym::Is(text[1])] + written(text.skip(2))
    } else {
        let first = if text[0] == '*' {
            Sym::Any
        } else if text[0] == '?' {
            Sym::One
        } else {
            Sym::Is(text[0])
        };
        seq![first] + written(text.skip(1))
    }
}

/// A text without wildcards.
pub open spec fn itself(text: Text) -> Seq<Sym> {
    text.map_values(|c: char| Sym::Is(c))
}

/// With anything before it.
pub open spec fn open_start(of: Seq<Sym>) -> Seq<Sym> {
    if of.len() > 0 && of[0] is Any {
        of
    } else {
        seq![Sym::Any] + of
    }
}

/// With anything after it.
pub open spec fn open_end(of: Seq<Sym>) -> Seq<Sym> {
    if of.len() > 0 && of.last() is Any {
        of
    } else {
        of.push(Sym::Any)
    }
}

/// What a wildcard or a character asks of a text whose letters are folded.
pub open spec fn asks_one(of: Sym, case: Case) -> Piece {
    match of {
        Sym::Is(c) => Piece::Is(fold(case, seq![c])),
        Sym::Any => Piece::Run,
        Sym::One => Piece::One,
    }
}

/// The same of a whole value.
pub open spec fn asks(of: Seq<Sym>, case: Case) -> Seq<Piece> {
    of.map_values(|one: Sym| asks_one(one, case))
}

/// Whether a text is a value: the whole of it, letter case as `case` has it.
pub open spec fn is_like(text: Text, of: Seq<Sym>, case: Case) -> bool {
    glob(fold(case, text), asks(of, case))
}

/// The characters `windash` takes for one another: "all possible permutations of the `-`, `/`,
/// `–` (en dash), `—` (em dash), and `―` (horizontal bar) characters".
pub open spec fn is_dash(c: char) -> bool {
    c == '-' || c == '/' || c == '\u{2013}' || c == '\u{2014}' || c == '\u{2015}'
}

/// Whether a character is one of a word, as pySigma's regular expression has it: a letter, a
/// digit or `_`.
pub open spec fn of_word(of: Sym) -> bool {
    of matches Sym::Is(c) && (letter_or_digit(c) || c == '_')
}

/// Whether Unicode has a character as a letter or a number.
pub uninterp spec fn letter_or_digit(c: char) -> bool;

/// Whether pySigma replaces the character at a place: a `-` or `/` with no word before it and one
/// behind it (`\B[-/]\b`).
pub open spec fn starts_flag(of: Seq<Sym>, i: int) -> bool {
    &&& of[i] == Sym::Is('-') || of[i] == Sym::Is('/')
    &&& i == 0 || !of_word(of[i - 1])
    &&& i + 1 < of.len() && of_word(of[i + 1])
}

/// Whether `windash` replaces the character at a place: every dash, or only those pySigma does.
pub open spec fn replaces(of: Seq<Sym>, every: bool, i: int) -> bool {
    starts_flag(of, i) || every && (of[i] matches Sym::Is(c) && is_dash(c))
}

/// Whether a value is another with some dashes for those that are replaced.
pub open spec fn permuted(of: Seq<Sym>, every: bool, made: Seq<Sym>) -> bool {
    &&& made.len() == of.len()
    &&& forall|i: int|
        0 <= i < of.len() ==> if replaces(of, every, i) {
            (#[trigger] made[i]) matches Sym::Is(c) && is_dash(c)
        } else {
            made[i] == of[i]
        }
}

/// How many characters of a value are replaced.
pub open spec fn replaced(of: Seq<Sym>, every: bool, n: nat) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        replaced(of, every, (n - 1) as nat) + if replaces(of, every, n - 1) {
            1nat
        } else {
            0
        }
    }
}

/// Every dash of a text as `-`: what makes the five interchangeable.
pub open spec fn dashed(of: Seq<Sym>) -> Seq<Sym> {
    of.map_values(
        |one: Sym|
            if one matches Sym::Is(c) && is_dash(c) {
                Sym::Is('-')
            } else {
                one
            },
    )
}

/// The two bytes of a unit of UTF-16.
pub open spec fn unit_bytes(unit: int, high_first: bool) -> Seq<u8> {
    let (high, low) = ((unit / 256) as u8, (unit % 256) as u8);
    if high_first {
        seq![high, low]
    } else {
        seq![low, high]
    }
}

/// A character in UTF-16: one unit, or the two of a surrogate pair.
pub open spec fn char_bytes(c: char, high_first: bool) -> Seq<u8> {
    let n = c as int;
    if n < 0x10000 {
        unit_bytes(n, high_first)
    } else {
        unit_bytes(0xD800 + (n - 0x10000) / 1024, high_first) + unit_bytes(
            0xDC00 + (n - 0x10000) % 1024,
            high_first,
        )
    }
}

/// "Encodes UTF16, e.g. `cmd` > `63 00 6d 00 64 00`".
pub open spec fn wide_bytes(text: Text, high_first: bool) -> Seq<u8>
    decreases text.len(),
{
    if text.len() == 0 {
        Seq::empty()
    } else {
        wide_bytes(text.drop_last(), high_first) + char_bytes(text.last(), high_first)
    }
}

/// How the bytes of a text are made before Base64 encodes them.
pub ghost enum Bytes {
    /// UTF-8: no modifier says another.
    Plain,
    /// `utf16le`, `wide`; and `utf16be`, which has the high byte first.
    Wide(bool),
    /// `utf16`: "prepends a byte order mark".
    Marked,
}

/// The bytes of a text.
pub open spec fn bytes_of(text: Text, how: Bytes) -> Seq<u8> {
    match how {
        Bytes::Plain => vstd::utf8::encode_utf8(text),
        Bytes::Wide(high_first) => wide_bytes(text, high_first),
        Bytes::Marked => seq![0xFFu8, 0xFEu8] + wide_bytes(text, false),
    }
}

/// A character whose UTF-16 is read byte by byte: itself and a NUL.
pub open spec fn beside_nul(of: Sym, high_first: bool) -> Seq<Sym> {
    match of {
        Sym::Is(c) => if high_first {
            seq![Sym::Is('\0'), of]
        } else {
            seq![of, Sym::Is('\0')]
        },
        _ => seq![of],
    }
}

/// A value of ASCII as its UTF-16 is read byte by byte.
pub open spec fn wide(of: Seq<Sym>, high_first: bool) -> Seq<Sym>
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        wide(of.drop_last(), high_first) + beside_nul(of.last(), high_first)
    }
}

/// Whether a value has characters of ASCII alone.
pub open spec fn of_ascii(of: Seq<Sym>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> ((#[trigger] of[i]) matches Sym::Is(c) ==> (c as u32) < 128)
}

/// A digit of Base64 (RFC 4648, table 1).
pub open spec fn digit(n: int) -> char {
    if n < 26 {
        ('A' as u8 + n) as u8 as char
    } else if n < 52 {
        ('a' as u8 + (n - 26)) as u8 as char
    } else if n < 62 {
        ('0' as u8 + (n - 52)) as u8 as char
    } else if n == 62 {
        '+'
    } else {
        '/'
    }
}

/// A byte of some, and zero behind them.
pub open spec fn byte(of: Seq<u8>, i: int) -> int {
    if 0 <= i < of.len() {
        of[i] as int
    } else {
        0
    }
}

/// The six bits with this number, of the bits of some bytes in a row.
pub open spec fn six(of: Seq<u8>, k: int) -> int {
    let (a, b, c) = (byte(of, k / 4 * 3), byte(of, k / 4 * 3 + 1), byte(of, k / 4 * 3 + 2));
    if k % 4 == 0 {
        a / 4
    } else if k % 4 == 1 {
        a % 4 * 16 + b / 16
    } else if k % 4 == 2 {
        b % 16 * 4 + c / 64
    } else {
        c % 64
    }
}

/// How many digits some bytes need: one for each six bits, begun or whole.
pub open spec fn digits(n: int) -> int {
    (8 * n + 5) / 6
}

/// Base64 of some bytes: "the value is encoded with Base64", its last group padded with `=`.
pub open spec fn base64(of: Seq<u8>) -> Text {
    Seq::new(
        ((of.len() + 2) / 3 * 4) as nat,
        |k: int|
            if k < digits(of.len() as int) {
                digit(six(of, k))
            } else {
                '='
            },
    )
}

/// "They have a static part in the middle that can be recognized": the digits all of whose bits
/// are the value's, when so many bytes stand before it in its group of three.
pub open spec fn base64_offset(of: Seq<u8>, before: int) -> Text {
    let from = digits(before);
    let to = 8 * (before + of.len()) / 6;
    Seq::new(
        if from < to {
            (to - from) as nat
        } else {
            0
        },
        |j: int| digit(six(Seq::new(before as nat, |i: int| 0u8) + of, from + j)),
    )
}

/// That part is the same whatever stands before and behind the value.
pub proof fn lemma_static(of: Seq<u8>, before: Seq<u8>, behind: Seq<u8>)
    requires
        of.len() > 1,
    ensures
        ({
            let place = (before.len() % 3) as int;
            let (whole, part) = (base64(before + of + behind), base64_offset(of, place));
            let from = before.len() / 3 * 4 + digits(place);
            from + part.len() <= whole.len() && whole.subrange(from, from + part.len()) == part
        }),
{
    let place = (before.len() % 3) as int;
    let all = before + of + behind;
    let (whole, part) = (base64(all), base64_offset(of, place));
    let from = before.len() / 3 * 4 + digits(place);
    let near = Seq::new(place as nat, |i: int| 0u8) + of;
    let groups = (before.len() / 3) as int;
    assert(before.len() == groups * 3 + place);
    assert(from + part.len() <= digits(all.len() as int));
    assert forall|j: int| 0 <= j < part.len() implies whole.subrange(from, from + part.len())[j]
        == part[j] by {
        let k = digits(place) + j;
        assert((groups * 4 + k) / 4 == groups + k / 4 && (groups * 4 + k) % 4 == k % 4);
        assert forall|i: int| place <= i < near.len() implies byte(near, i) == byte(
            all,
            groups * 3 + i,
        ) by {}
        assert(six(near, k) == six(all, groups * 4 + k));
    }
    assert(whole.subrange(from, from + part.len()) =~= part);
}

} // verus!
