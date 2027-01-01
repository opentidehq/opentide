//! What a Sigma rule means, apart from its lowering: the specification's sentences, and the
//! profile's answers (`data/catalogs/sigma/mir/profile.toml`), as definitions.
//!
//! Nothing here speaks of a module, and the lowering is proved to say the same. What Sigma leaves
//! to a product is asked of the environment, under the name of the profile's open value.
//!
//! Only ghost code: a normal build has none of it.
#![cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes a method for each field of an enum, with no doc"
    )
)]
#[cfg(verus_keep_ghost)]
use opentide_core::datasets::{glob_tokens, wild};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Env, Fate, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{date_part, present};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::visible;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{as_number, converted, in_network, said};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, Piece, fold, glob, has_word, regex_matches};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth, all, any, not};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Order, Record, Text, Value, column, key, keys, leaves, one, own, rank,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{As, Case, DatePart, Dialect, Fraction, Kind, WordPart};
#[cfg(verus_keep_ghost)]
use opentide_sigma::rule::{
    Condition, Detection, Document, Expr, Field, Filter, Logsource, Of, Scalar, Search,
    Value as Given, Word,
};
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::encode_utf8;

#[cfg(verus_keep_ghost)]
use crate::told::exact::{May, all_of, answered, any_of, not_of, only};

#[cfg(verus_keep_ghost)]
use super::modifier::{Modifier, Reading, Size, modifiers};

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

/// Whether a backslash before a character says that it is a plain one: it is "used for escaping of
/// wildcards `*` and `?` as well as the backslash character itself".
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

/// Whether Unicode has a character as a letter or a number: what `\w` is in Python, besides `_`. A
/// mark that is written on a letter is neither.
pub open spec fn letter_or_digit(c: char) -> bool {
    let kind = opentide_semantics::unicode::category(c).0;
    kind == 'L' || kind == 'N'
}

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

/// UTF-16: it "Transforms value to UTF16-LE encoding, e.g. `cmd` > `63 00 6d 00 64 00`", and
/// with `high_first` to the big-endian one.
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
    forall|i: int|
        0 <= i < of.len() ==> ((#[trigger] of[i]) matches Sym::Is(c) ==> (c as u32) < 128)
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

/// "the encoded values have a static part in the middle that can be recognized": the digits all of
/// whose bits are the value's, when so many bytes stand before it in its group of three.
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

/// A regular expression, and how it is read.
pub ghost struct Regex {
    /// What it is.
    pub pattern: Text,
    /// `i`: letter case does not matter.
    pub any_case: bool,
    /// `m`: `^` and `$` are those of a line.
    pub lines: bool,
    /// `s`: `.` is a line's end too.
    pub dots: bool,
    /// `x`: white space in it means nothing.
    pub spaced: bool,
    /// Whether the rule says which part of the field it matches.
    pub anchored: bool,
}

/// One thing that a field is compared with.
pub ghost enum What {
    /// `null`.
    Null,
    /// A number.
    Number(Scalar),
    /// A text, with its wildcards.
    Text(Seq<Sym>),
    /// A text whose UTF-16 is meant.
    Encoded(Seq<Sym>, Bytes),
    /// `re`.
    Pattern(Regex),
    /// `fieldref`: another field, and whether anything may stand before and after its value.
    Other(Text, bool, bool),
    /// `cidr`.
    Network(Text),
}

/// A value before any modifier: "All values are treated as case-insensitive strings", but a number
/// stays one, for the comparisons of size. `None` where it has no reading.
pub open spec fn first(of: Scalar) -> Option<What> {
    match of {
        Scalar::Null => Some(What::Null),
        Scalar::Bool(is) => Some(
            What::Text(
                itself(
                    if is {
                        "true"@
                    } else {
                        "false"@
                    },
                ),
            ),
        ),
        Scalar::Int(_) | Scalar::Real(_) => Some(What::Number(of)),
        Scalar::Text(text) => Some(What::Text(written(text@))),
        Scalar::Unread => None,
    }
}

/// Whether a value has no wildcard.
pub open spec fn is_plain(of: Seq<Sym>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]) is Is
}

/// The text of a value without wildcards.
pub open spec fn text_in(of: Seq<Sym>) -> Text {
    of.map_values(
        |one: Sym|
            match one {
                Sym::Is(c) => c,
                _ => ' ',
            },
    )
}

/// Whether a letter is one of the flags that a regular expression may begin with.
pub open spec fn is_flag(c: char) -> bool {
    c == 'i' || c == 'm' || c == 's' || c == 'x'
}

/// Where the flags that a regular expression begins with end: at the `)` of `(?i)`.
pub open spec fn flags_end(of: Text, n: int) -> bool {
    &&& 2 < n < of.len()
    &&& of[0] == '(' && of[1] == '?' && of[n] == ')'
    &&& forall|i: int| 2 <= i < n ==> is_flag(#[trigger] of[i])
}

/// Whether one of those flags is there.
pub open spec fn has_flag(of: Text, n: int, c: char) -> bool {
    exists|i: int| 2 <= i < n && #[trigger] of[i] == c
}

/// A regular expression as a rule writes it: a leading `(?i)`, `(?m)`, `(?s)` or `(?x)` says how
/// all of it is read.
pub open spec fn flagged(of: Regex) -> Regex
    decreases of.pattern.len(),
{
    let p = of.pattern;
    if exists|n: int| flags_end(p, n) {
        let n = choose|n: int| flags_end(p, n);
        flagged(
            Regex {
                pattern: p.skip(n + 1),
                any_case: of.any_case || has_flag(p, n, 'i'),
                lines: of.lines || has_flag(p, n, 'm'),
                dots: of.dots || has_flag(p, n, 's'),
                spaced: of.spaced || has_flag(p, n, 'x'),
                ..of
            },
        )
    } else {
        of
    }
}

/// A regular expression with no flags of its own.
pub open spec fn bare(pattern: Text) -> Regex {
    Regex { pattern, any_case: false, lines: false, dots: false, spaced: false, anchored: false }
}

/// A regular expression that has to match at the start of the field, or up to its end. A comment
/// (`x`) ends with its line. With `startswith` "The value is expected at the beginning of the
/// field's content", and with `endswith` at its end. The specification wins here over pySigma,
/// which only adds `.*` on the open side and leaves the other to the product's search.
pub open spec fn anchored(of: Regex, start: bool) -> Regex {
    let close = if of.spaced {
        "\n)"@
    } else {
        ")"@
    };
    Regex {
        pattern: if start {
            "\\A(?:"@ + of.pattern + close
        } else {
            "(?:"@ + of.pattern + close + "\\z"@
        },
        anchored: true,
        ..of
    }
}

/// Whether a value has a placeholder, `%name%`, which only a pipeline can fill.
pub open spec fn has_placeholder(of: Seq<Sym>) -> bool {
    exists|i: int, j: int| #[trigger] is_placeholder(of, i, j)
}

/// Whether one stands between these two places.
pub open spec fn is_placeholder(of: Seq<Sym>, i: int, j: int) -> bool {
    &&& 0 <= i && i + 1 < j < of.len()
    &&& of[i] == Sym::Is('%') && of[j] == Sym::Is('%')
    &&& forall|k: int|
        i < k < j ==> !((#[trigger] of[k]) matches Sym::Is(c) && (c == '%' || escapable(c)))
}

/// Whether a modifier has something to do with a value. One that has not makes the whole entry a
/// part that nobody defines.
pub open spec fn takes(m: Modifier, how: Reading, of: Scalar, from: What) -> bool {
    match m {
        Modifier::Contains | Modifier::StartsWith | Modifier::EndsWith => match from {
            What::Text(_) | What::Pattern(_) | What::Other(..) => true,
            What::Encoded(p, Bytes::Wide(_)) => of_ascii(p),
            _ => false,
        },
        Modifier::AnyCase | Modifier::Lines | Modifier::Dots => from is Pattern,
        Modifier::Re => of is Text,
        Modifier::Wide(_) | Modifier::Marked => from is Text,
        Modifier::Base64 | Modifier::Base64Offset => match from {
            What::Text(p) => is_plain(p),
            What::Encoded(p, _) => is_plain(p),
            _ => false,
        },
        Modifier::Cidr => from matches What::Text(p) && is_plain(p),
        Modifier::FieldRef => from matches What::Text(p) && is_plain(p) && p.len() > 0,
        Modifier::Expand => match from {
            What::Text(p) => !has_placeholder(p),
            What::Encoded(p, _) => !has_placeholder(p),
            What::Pattern(r) => !has_placeholder(itself(r.pattern)),
            _ => true,
        },
        // pySigma refuses a value with more than three; past that many, no list says them all.
        Modifier::Windash => from matches What::Text(p) && match how {
            Reading::Flags => replaced(p, false, p.len()) <= 3,
            Reading::Every => replaced(p, true, p.len()) <= 3,
            Reading::Alike => true,
        },
        Modifier::Other => false,
        _ => true,
    }
}

/// With anything before a value, and anything after it.
pub open spec fn opened(of: Seq<Sym>, m: Modifier) -> Seq<Sym> {
    match m {
        Modifier::StartsWith => open_end(of),
        Modifier::EndsWith => open_start(of),
        _ => open_end(open_start(of)),
    }
}

/// Whether a modifier makes one thing of another. `windash` and `base64offset` make several.
pub open spec fn becomes(m: Modifier, how: Reading, of: Scalar, from: What, to: What) -> bool {
    match m {
        Modifier::Contains | Modifier::StartsWith | Modifier::EndsWith => match from {
            What::Text(p) => to == What::Text(opened(p, m)),
            What::Encoded(p, Bytes::Wide(high_first)) => to == What::Text(
                opened(wide(p, high_first), m),
            ),
            What::Other(name, before, after) => to == What::Other(
                name,
                before || !(m is StartsWith),
                after || !(m is EndsWith),
            ),
            What::Pattern(r) => to == What::Pattern(
                match m {
                    Modifier::StartsWith => anchored(r, true),
                    Modifier::EndsWith => anchored(r, false),
                    _ => Regex { anchored: true, ..r },
                },
            ),
            _ => false,
        },
        Modifier::AnyCase => from matches What::Pattern(r) && to == What::Pattern(
            Regex { any_case: true, ..r },
        ),
        Modifier::Lines => from matches What::Pattern(r) && to == What::Pattern(
            Regex { lines: true, ..r },
        ),
        Modifier::Dots => from matches What::Pattern(r) && to == What::Pattern(
            Regex { dots: true, ..r },
        ),
        Modifier::Re => of matches Scalar::Text(pattern) && to == What::Pattern(
            flagged(bare(pattern@)),
        ),
        Modifier::Wide(high_first) => from matches What::Text(p) && to == What::Encoded(
            p,
            Bytes::Wide(high_first),
        ),
        Modifier::Marked => from matches What::Text(p) && to == What::Encoded(p, Bytes::Marked),
        Modifier::Base64 => to == What::Text(itself(base64(encoded(from)))),
        Modifier::Base64Offset => exists|before: int|
            0 <= before < 3 && to == What::Text(
                itself(#[trigger] base64_offset(encoded(from), before)),
            ),
        Modifier::Cidr => from matches What::Text(p) && to == What::Network(text_in(p)),
        Modifier::FieldRef => from matches What::Text(p) && to == What::Other(
            text_in(p),
            false,
            false,
        ),
        Modifier::Windash => from matches What::Text(p) && to matches What::Text(q) && match how {
            Reading::Flags => permuted(p, false, q),
            Reading::Every => permuted(p, true, q),
            Reading::Alike => q == dashed(p),
        },
        _ => to == from,
    }
}

/// The bytes that Base64 encodes.
pub open spec fn encoded(of: What) -> Seq<u8> {
    match of {
        What::Text(p) => bytes_of(text_in(p), Bytes::Plain),
        What::Encoded(p, how) => bytes_of(text_in(p), how),
        _ => Seq::empty(),
    }
}

/// A set of things that a field is compared with.
pub type Several = spec_fn(What) -> bool;

/// What a value stands for after some modifiers, each over what the one before it made: "modifiers
/// are applied in the given order".
pub open spec fn made(of: Scalar, ms: Seq<Modifier>, how: Reading) -> Several
    decreases ms.len(),
{
    if ms.len() == 0 {
        |w: What| first(of) == Some(w)
    } else {
        let before = made(of, ms.drop_last(), how);
        let m = ms.last();
        |w: What| exists|u: What| #[trigger] before(u) && becomes(m, how, of, u, w)
    }
}

/// Whether each modifier has something to do with what it is given.
pub open spec fn taken_by(of: Scalar, ms: Seq<Modifier>, how: Reading) -> bool
    decreases ms.len(),
{
    if ms.len() == 0 {
        first(of) is Some
    } else {
        let before = made(of, ms.drop_last(), how);
        &&& taken_by(of, ms.drop_last(), how)
        &&& forall|u: What| #[trigger] before(u) ==> takes(ms.last(), how, of, u)
    }
}

/// UTF-16 without a Base64 after it is read byte by byte, each byte a character, which only ASCII
/// allows; and no text has the bytes of a byte order mark.
pub open spec fn as_read(of: What) -> What {
    match of {
        What::Encoded(p, Bytes::Wide(high_first)) => What::Text(wide(p, high_first)),
        _ => of,
    }
}

/// Whether it can be read so.
pub open spec fn can_be_read(of: What) -> bool {
    of matches What::Encoded(p, how) ==> how is Wide && of_ascii(p)
}

/// What a value of an entry stands for.
pub open spec fn stands_for(of: Scalar, ms: Seq<Modifier>, how: Reading) -> Several {
    let before = made(of, ms, how);
    |w: What| exists|u: What| #[trigger] before(u) && as_read(u) == w
}

/// Whether a modifier makes several values out of one.
pub open spec fn several(m: Modifier) -> bool {
    m is Windash || m is Base64Offset
}

/// Whether each such modifier is there once at most: pySigma refuses a second `windash` or
/// `base64offset` ("can only be applied once to a value").
pub open spec fn once(ms: Seq<Modifier>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < ms.len() && several(#[trigger] ms[i]) ==> #[trigger] ms[j] != ms[i]
}

/// Whether a value of an entry has a reading.
pub open spec fn readable(of: Scalar, ms: Seq<Modifier>, how: Reading) -> bool {
    let before = made(of, ms, how);
    &&& once(ms)
    &&& taken_by(of, ms, how)
    &&& forall|u: What| #[trigger] before(u) ==> can_be_read(u)
}

/// Whether pySigma replaces every dash of a value.
pub open spec fn same_dashes(of: Seq<Sym>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> replaces(of, false, i) == #[trigger] replaces(of, true, i)
}

/// Whether the two readings of `windash` part for a value.
pub open spec fn parts(of: Scalar, ms: Seq<Modifier>) -> bool
    decreases ms.len(),
{
    if ms.len() == 0 {
        false
    } else {
        let before = made(of, ms.drop_last(), Reading::Flags);
        parts(of, ms.drop_last()) || ms.last() is Windash && exists|u: What| #[trigger]
            before(u) && (u matches What::Text(p) && !same_dashes(p))
    }
}

/// Whether a modifier leaves the dashes of a value to be compared as they are.
pub open spec fn leaves_dashes(m: Modifier) -> bool {
    match m {
        Modifier::All
        | Modifier::Neq
        | Modifier::Cased
        | Modifier::Windash
        | Modifier::Contains
        | Modifier::StartsWith
        | Modifier::EndsWith => true,
        _ => false,
    }
}

/// How the specification's `windash` is read: where nothing encodes the value, by taking every
/// dash for the same, which is what trying each permutation comes to.
pub open spec fn as_specified(ms: Seq<Modifier>) -> Reading {
    if forall|i: int| 0 <= i < ms.len() ==> leaves_dashes(#[trigger] ms[i]) {
        Reading::Alike
    } else {
        Reading::Every
    }
}

/// What a rule is asked of: an event, and what its language leaves to a product.
pub ghost struct Asked {
    /// The product, or the person, that answers what Sigma leaves open.
    pub env: Env,
    /// Its cuts of a text into words.
    pub own: Map<Text, Text>,
    /// Whose regular expressions a rule has.
    pub regex: Dialect,
    /// The event.
    pub row: Record,
}

/// Which of some answers the product has for an open value of the profile: the first where it
/// says nothing.
pub open spec fn answer(q: Asked, name: Text, n: nat) -> int {
    let nth = (q.env.opened)("sigma:"@ + name).nth;
    if nth < n {
        nth as int
    } else {
        0
    }
}

/// The field of an event.
pub open spec fn field_of(q: Asked, name: Text) -> Value {
    one(column(Value::Map(q.row), name))
}

/// How letter case is ignored: "A to Z, or Unicode's simple or full folding" (`letter_case`).
pub open spec fn any_case(q: Asked) -> Case {
    let n = answer(q, "letter_case"@, 3);
    if n == 0 {
        Case::Ascii
    } else if n == 1 {
        Case::Simple
    } else {
        Case::Full
    }
}

/// The same for a regular expression, which compares character with character.
pub open spec fn any_case_of_one(q: Asked) -> Case {
    if any_case(q) is Ascii {
        Case::Ascii
    } else {
        Case::Simple
    }
}

/// Whether letter case can matter for a character or a wildcard: a folding turns no other
/// character into one of ASCII that is no letter, but may change how many there are.
pub open spec fn cased(of: Sym) -> bool {
    match of {
        Sym::Is(c) => 'a' <= c <= 'z' || 'A' <= c <= 'Z' || c as u32 >= 128,
        Sym::Any => false,
        Sym::One => true,
    }
}

/// Whether letter case can matter for what a field is compared with.
pub open spec fn has_case(of: What) -> bool {
    match of {
        What::Text(p) => exists|i: int| 0 <= i < p.len() && cased(#[trigger] p[i]),
        // `1e21`.
        What::Number(n) => n is Real,
        _ => false,
    }
}

/// "All values are treated as case-insensitive strings", without `cased`.
pub open spec fn case_of(q: Asked, of: Several, exact: bool) -> Case {
    if !exact && exists|w: What| #[trigger] of(w) && has_case(w) {
        any_case(q)
    } else {
        Case::Exact
    }
}

/// The value of a number.
pub open spec fn number_of(of: Scalar) -> Value {
    match of {
        Scalar::Int(n) => Value::Int(n as int),
        Scalar::Real(x) => Value::Real(x.to_bits_spec()),
        _ => Value::Missing,
    }
}

/// A text as a value of an entry has it.
pub open spec fn as_syms(of: What) -> Seq<Sym> {
    match of {
        What::Text(p) => p,
        What::Number(n) => match as_text(number_of(n)) {
            Some(text) => itself(text),
            None => Seq::empty(),
        },
        _ => Seq::empty(),
    }
}

/// `true` where one of some is, else unknown where one of them is.
pub open spec fn some<A>(of: spec_fn(A) -> bool, says: spec_fn(A) -> Truth) -> Truth {
    if exists|a: A| #[trigger] of(a) && says(a) is True {
        Truth::True
    } else if exists|a: A| #[trigger] of(a) && says(a) is Unknown {
        Truth::Unknown
    } else {
        Truth::False
    }
}

/// The kinds of things that a field is compared with, each by a comparison of its own.
pub ghost enum Sort {
    /// `null`.
    Null,
    /// The empty text.
    Empty,
    /// Texts and numbers.
    Texts,
    /// Regular expressions, by how they are read.
    Patterns(Regex),
    /// Other fields, by what may stand around their values.
    Others(bool, bool),
    /// Networks.
    Networks,
}

/// The kind of one.
pub open spec fn sort_of(of: What) -> Sort {
    match of {
        What::Null => Sort::Null,
        What::Text(p) if p.len() == 0 => Sort::Empty,
        What::Text(_) | What::Encoded(..) | What::Number(_) => Sort::Texts,
        What::Pattern(r) => Sort::Patterns(Regex { pattern: Seq::empty(), ..r }),
        What::Other(_, before, after) => Sort::Others(before, after),
        What::Network(_) => Sort::Networks,
    }
}

/// Those of some that are of a kind.
pub open spec fn of_sort(of: Several, sort: Sort) -> Several {
    |w: What| of(w) && sort_of(w) == sort
}

/// Whether there is nothing to compare: no value, or an empty list.
pub open spec fn is_nothing(v: Value) -> bool {
    one(v) is Missing || one(v) == Value::List(Seq::empty())
}

/// What a comparison says of a field, by what it says of one value: "Sigma does not say what a
/// comparison does with a field of several values" (`lists`): one of them, every one, none can be
/// compared, or all of them as one text.
pub open spec fn over_values(q: Asked, v: Value, says: spec_fn(Value) -> Truth) -> Truth {
    let how = answer(q, "lists"@, 4);
    match one(v) {
        Value::List(items) if how == 0 => if items.len() == 0 {
            Truth::Unknown
        } else {
            any(items.map_values(says))
        },
        Value::List(items) if how == 1 => if items.len() == 0 {
            Truth::Unknown
        } else {
            all(items.map_values(says))
        },
        Value::List(_) if how == 2 => Truth::Unknown,
        v => says(v),
    }
}

/// "Sigma does not say whether a comparison with a field the event does not have is false, so that
/// `not` makes it true, or unknown" (`missing`).
pub open spec fn undecided(q: Asked, of: Truth) -> Truth {
    if of is Unknown && answer(q, "missing"@, 2) == 0 {
        Truth::False
    } else {
        of
    }
}

/// What a value says beside one of the things that a field is compared with.
pub type Says = spec_fn(Value, What) -> Truth;

/// What one value of a field says of some things: one of them is enough.
pub open spec fn one_says(of: Several, says: Says) -> spec_fn(Value) -> Truth {
    |a: Value| some(of, |w: What| says(a, w))
}

/// What a comparison of a field with some things says.
pub open spec fn tested(q: Asked, v: Value, of: Several, says: Says) -> Truth {
    undecided(q, over_values(q, v, one_says(of, says)))
}

/// What comparing two texts says; nothing where one side is none.
pub open spec fn both_texts(a: Value, b: Value, says: spec_fn(Text, Text) -> bool) -> Truth {
    if is_nothing(a) || is_nothing(b) {
        Truth::Unknown
    } else {
        match (as_text(a), as_text(b)) {
            (Some(a), Some(b)) => said(says(a, b)),
            _ => Truth::Unknown,
        }
    }
}

/// Whether one value of a field is a text of an entry.
pub open spec fn like(case: Case) -> Says {
    |v: Value, of: What|
        match as_text(v) {
            Some(text) if !is_nothing(v) => said(is_like(text, as_syms(of), case)),
            _ => Truth::Unknown,
        }
}

/// How a regular expression is read beside its pattern.
pub open spec fn flags_of(of: Regex) -> Text {
    let s = if of.dots {
        "s"@
    } else {
        Seq::empty()
    };
    let m = if of.lines {
        "m"@
    } else {
        Seq::empty()
    };
    let x = if of.spaced {
        "x"@
    } else {
        Seq::empty()
    };
    s + m + x
}

/// Whether a regular expression matches one value: "Sigma does not say whether" it "has to match
/// the whole of a field or a part of it" (`regex_span`), unless the rule does.
pub open spec fn matches_one(q: Asked, v: Value, r: Regex) -> Truth {
    matches_over(
        q,
        v,
        r,
        if !r.anchored && answer(q, "regex_span"@, 2) == 1 {
            Asks::Whole
        } else {
            Asks::Part
        },
    )
}

/// Whether it matches one value, so much of it.
pub open spec fn matches_over(q: Asked, v: Value, r: Regex, asks: Asks) -> Truth {
    let case = if r.any_case {
        any_case_of_one(q)
    } else {
        Case::Exact
    };
    match as_text(v) {
        Some(text) if !is_nothing(v) => match regex_matches(
            q.regex,
            r.pattern,
            flags_of(r),
            case,
            asks,
            text,
        ) {
            Some(found) => said(found.len() > 0),
            None => Truth::Unknown,
        },
        _ => Truth::Unknown,
    }
}

/// The same of any that is one.
pub open spec fn matching(q: Asked) -> Says {
    |v: Value, of: What|
        match of {
            What::Pattern(r) => matches_one(q, v, r),
            _ => Truth::Unknown,
        }
}

/// Whether one value is an address of a network.
pub open spec fn within() -> Says {
    |v: Value, of: What|
        match of {
            What::Network(n) if !is_nothing(v) => in_network(one(v), Value::Str(n)),
            _ => Truth::Unknown,
        }
}

/// The values of another field that one is compared with, by what a field of several values does.
pub open spec fn values_of(q: Asked, name: Text) -> Seq<Value> {
    let how = answer(q, "lists"@, 4);
    match field_of(q, name) {
        // There is nothing in it to compare with. No text of Sigma's says whether it equals a
        // field that is absent; read here as the module's specification reads it, which is no.
        Value::List(items) if items.len() == 0 => seq![Value::List(items)],
        Value::List(items) if how < 2 => items.map_values(|v: Value| one(v)),
        Value::List(_) if how == 2 => seq![Value::Missing],
        v => seq![v],
    }
}

/// Whether a field counts as absent beside another one: it has no value, or several where the
/// product can compare none of them (`lists`), as in [`values_of`]. Sigma does not say so of the
/// field that is tested; both sides are read alike here.
pub open spec fn counts_absent(q: Asked, v: Value) -> bool {
    match one(v) {
        Value::Missing => true,
        Value::List(items) => items.len() > 0 && answer(q, "lists"@, 4) == 2,
        _ => false,
    }
}

/// Whether one text is the other, starts with it, ends with it or has it.
pub open spec fn beside(a: Text, b: Text, before: bool, after: bool) -> bool {
    use opentide_semantics::text::{contains, ends, starts};
    match (before, after) {
        (false, false) => a == b,
        (false, true) => starts(a, b),
        (true, false) => ends(a, b),
        (true, true) => contains(a, b),
    }
}

/// The values that some other fields have.
pub open spec fn theirs(q: Asked, of: Several) -> spec_fn(Value) -> bool {
    |b: Value|
        exists|w: What| #[trigger]
            of(w) && (w matches What::Other(name, ..) && values_of(q, name).contains(b))
}

/// Whether one value is one of another field.
pub open spec fn is_theirs(case: Case, before: bool, after: bool, a: Value) -> spec_fn(
    Value,
) -> Truth {
    |b: Value|
        both_texts(a, b, |a: Text, b: Text| beside(fold(case, a), fold(case, b), before, after))
}

/// Whether one value is one of those of some fields.
pub open spec fn one_of_theirs(
    q: Asked,
    of: Several,
    case: Case,
    before: bool,
    after: bool,
) -> spec_fn(Value) -> Truth {
    |a: Value| some(theirs(q, of), is_theirs(case, before, after, a))
}

/// Whether a field is another one. "Sigma does not say whether two fields that are both absent are
/// equal" (`fieldref`).
pub open spec fn as_other(
    q: Asked,
    v: Value,
    of: Several,
    before: bool,
    after: bool,
    exact: bool,
) -> Truth {
    let case = if exact {
        Case::Exact
    } else {
        any_case(q)
    };
    if counts_absent(q, v) && theirs(q, of)(Value::Missing) && answer(q, "fieldref"@, 2) == 1 {
        Truth::True
    } else {
        undecided(q, over_values(q, v, one_of_theirs(q, of, case, before, after)))
    }
}

/// Whether a field is there: with a value, or with an empty text. This differs from the
/// specification, whose check "only verifies the presence of a field, not its value, be it empty or
/// null", so counts a field that is there and null as existing. The MIR has one value for null and
/// absent, so it cannot be told here (#5454).
pub open spec fn is_there(v: Value) -> bool {
    !(v is Missing) && v != Value::List(Seq::empty())
}

/// The empty text alone.
pub open spec fn empty_text() -> Several {
    |w: What| w == What::Text(Seq::empty())
}

/// Whether a field is an empty text.
pub open spec fn is_empty(q: Asked, v: Value) -> Truth {
    over_values(q, v, one_says(empty_text(), like(Case::Exact)))
}

/// Whether a field is not there, or is an empty text.
pub open spec fn absent_or_empty(q: Asked, v: Value) -> Truth {
    said(!is_there(v) || is_empty(q, v) is True)
}

/// What `null` says of a field: absent, or absent or empty, as the product has it (`null`).
pub open spec fn is_null(q: Asked, v: Value) -> Truth {
    if answer(q, "null"@, 2) == 0 {
        said(!is_there(v))
    } else {
        absent_or_empty(q, v)
    }
}

/// What a comparison with the things of one kind says, one of which is enough: "lists of values
/// are linked with *OR*".
pub open spec fn compared(q: Asked, v: Value, all: Several, sort: Sort, exact: bool) -> Truth {
    let of = of_sort(all, sort);
    match sort {
        Sort::Null => is_null(q, v),
        // And so does that of `''` (`empty`).
        Sort::Empty => if answer(q, "empty"@, 2) == 0 {
            undecided(q, is_empty(q, v))
        } else {
            absent_or_empty(q, v)
        },
        Sort::Texts => tested(q, v, of, like(case_of(q, of, exact))),
        Sort::Patterns(_) => tested(q, v, of, matching(q)),
        Sort::Others(before, after) => as_other(q, v, of, before, after, exact),
        Sort::Networks => tested(q, v, of, within()),
    }
}

/// The kinds that some things are of.
pub open spec fn sorts_of(of: Several) -> spec_fn(Sort) -> bool {
    |sort: Sort| exists|w: What| #[trigger] of(w) && sort_of(w) == sort
}

/// What the things of each kind say.
pub open spec fn by_sort(q: Asked, v: Value, of: Several, exact: bool) -> spec_fn(Sort) -> Truth {
    |sort: Sort| compared(q, v, of, sort, exact)
}

/// What comparing a field with some things says: one of them.
pub open spec fn is_one_of(q: Asked, v: Value, of: Several, exact: bool) -> Truth {
    some(sorts_of(of), by_sort(q, v, of, exact))
}

/// The last comparison of size among some modifiers.
pub open spec fn size_in(ms: Seq<Modifier>) -> Option<Size>
    decreases ms.len(),
{
    if ms.len() == 0 {
        None
    } else {
        match ms.last() {
            Modifier::Size(size) => Some(size),
            _ => size_in(ms.drop_last()),
        }
    }
}

/// The last part of a time among them.
pub open spec fn part_in(ms: Seq<Modifier>) -> Option<DatePart>
    decreases ms.len(),
{
    if ms.len() == 0 {
        None
    } else {
        match ms.last() {
            Modifier::Part(part) => Some(part),
            _ => part_in(ms.drop_last()),
        }
    }
}

/// How two values stand by size, where they have an order.
pub open spec fn stands(a: Value, b: Value, size: Option<Size>) -> Truth {
    let (x, y) = (key(one(a)), key(one(b)));
    match size {
        None => said(x == y),
        Some(size) => if rank(x) != rank(y) {
            Truth::Unknown
        } else {
            let order = keys(x, y);
            said(
                match size {
                    Size::Lt => order is Before,
                    Size::Le => !(order is After),
                    Size::Gt => order is After,
                    Size::Ge => !(order is Before),
                },
            )
        },
    }
}

/// Whether one value is less than a number, or more. "Sigma compares sizes of numbers […] and does
/// not say what a field does that holds a number as a text" (`conversion`): it is read as one, only
/// where both sides are, or not at all.
pub open spec fn sized(v: Value, n: Value, size: Option<Size>, how: int) -> Truth {
    let to = if how == 0 {
        Some(As::Number)
    } else if how == 1 {
        Some(As::Auto)
    } else {
        None
    };
    if is_nothing(v) {
        Truth::Unknown
    } else {
        match converted(to, one(v), n) {
            Some((a, b)) => stands(a, b, size),
            None => Truth::Unknown,
        }
    }
}

/// Each value of a field, read another way; one that has no such reading is left out.
pub open spec fn each_read(v: Value, read: spec_fn(Value) -> Value) -> Value {
    match one(v) {
        Value::List(items) => Value::List(
            present(
                items.map_values(
                    |item: Value|
                        if one(item) is Missing || one(item) is List {
                            Value::Missing
                        } else {
                            read(one(item))
                        },
                ),
            ),
        ),
        Value::Missing => Value::Missing,
        v => read(v),
    }
}

/// A part of a time, in the zone of "whatever clock the log was written with" (`time_zone`).
pub open spec fn part_of(q: Asked, v: Value, part: DatePart) -> Value {
    match cast(v, Kind::Time, None, Fraction::Cut) {
        Value::Time(at) => Value::Int(date_part(at, part, zone_of(q))),
        _ => Value::Missing,
    }
}

/// That zone.
pub open spec fn zone_of(q: Asked) -> Text {
    opentide_semantics::env::taken(
        q.env,
        opentide_semantics::module::Choice::Open(
            opentide_semantics::module::Open::<Text> { id: "sigma:time_zone"@, candidates: None },
        ),
    )
}

/// The same of any that is a number.
pub open spec fn sizes(size: Option<Size>, how: int) -> Says {
    |v: Value, of: What|
        match of {
            What::Number(n) => sized(v, number_of(n), size, how),
            _ => Truth::Unknown,
        }
}

/// How a part of a time is read.
pub open spec fn part_read(q: Asked, part: DatePart) -> spec_fn(Value) -> Value {
    |a: Value| part_of(q, a, part)
}

/// What a comparison of size, or with a part of a time, says.
pub open spec fn measured(q: Asked, v: Value, of: Several, ms: Seq<Modifier>) -> Truth {
    let size = size_in(ms);
    match part_in(ms) {
        Some(part) => tested(q, each_read(v, part_read(q, part)), of, sizes(size, 2)),
        None => tested(q, v, of, sizes(size, answer(q, "conversion"@, 3))),
    }
}

/// How a text is read with every dash as `-`.
pub open spec fn dash_read() -> spec_fn(Value) -> Value {
    |a: Value|
        match as_text(a) {
            Some(text) => Value::Str(text_in(dashed(itself(text)))),
            None => Value::Missing,
        }
}

/// A text with every dash as `-`; of several, of each that has a text.
pub open spec fn with_one_dash(v: Value) -> Value {
    each_read(v, dash_read())
}

/// Whether a modifier is among some.
pub open spec fn has(ms: Seq<Modifier>, one: Modifier) -> bool {
    exists|i: int| 0 <= i < ms.len() && #[trigger] ms[i] == one
}

/// Whether an entry asks for a comparison of size.
pub open spec fn asks_size(ms: Seq<Modifier>) -> bool {
    size_in(ms) is Some || part_in(ms) is Some
}

/// Whether the values of an entry have a reading.
pub open spec fn all_readable(f: Field, how: Reading) -> bool {
    let ms = modifiers(f.modifiers@);
    &&& forall|i: int| 0 <= i < f.values@.len() ==> readable((#[trigger] f.values@[i]).of, ms, how)
    &&& asks_size(ms) ==> forall|i: int, w: What|
        0 <= i < f.values@.len() && #[trigger] stands_for(f.values@[i].of, ms, how)(w)
            ==> w is Number
}

/// Whether the two readings of `windash` part in an entry: "one test where the two are the same".
pub open spec fn two_readings(f: Field) -> bool {
    let ms = modifiers(f.modifiers@);
    !all_readable(f, Reading::Flags) && has(ms, Modifier::Windash) || exists|i: int|
        0 <= i < f.values@.len() && parts((#[trigger] f.values@[i]).of, ms)
}

/// Whether an entry of a map says something that this language defines. An empty list is
/// `null` to pySigma ("no value: map to none type"), after any modifier that means something,
/// but `exists`, which wants one value.
pub open spec fn has_meaning(f: Field) -> bool {
    let ms = modifiers(f.modifiers@);
    if has(ms, Modifier::Exists) {
        f.values@.len() == 1 && f.values@[0].of is Bool && all_readable(f, Reading::Flags)
    } else if f.values@.len() == 0 {
        once(ms) && !(has(ms, Modifier::Other))
    } else if two_readings(f) {
        all_readable(f, as_specified(ms))
    } else {
        all_readable(f, Reading::Flags)
    }
}

/// Which reading of `windash` a product has: what pySigma refuses has only the specification's.
pub open spec fn reading(q: Asked, f: Field) -> Reading {
    if two_readings(f) && (!all_readable(f, Reading::Flags) || answer(q, "windash"@, 2) == 1) {
        as_specified(modifiers(f.modifiers@))
    } else {
        Reading::Flags
    }
}

/// What a field is compared with, by the values between two places.
pub open spec fn between(f: Field, how: Reading, from: int, to: int) -> Several {
    let ms = modifiers(f.modifiers@);
    |w: What| exists|i: int| from <= i < to && #[trigger] stands_for(f.values@[i].of, ms, how)(w)
}

/// What some values of an entry say of a field.
pub open spec fn some_values(
    q: Asked,
    v: Value,
    f: Field,
    how: Reading,
    from: int,
    to: int,
) -> Truth {
    let ms = modifiers(f.modifiers@);
    let of = between(f, how, from, to);
    let v = if how is Alike {
        with_one_dash(v)
    } else {
        v
    };
    if asks_size(ms) {
        measured(q, v, of, ms)
    } else {
        is_one_of(q, v, of, has(ms, Modifier::Cased))
    }
}

/// `not`, or not.
pub open spec fn turned_if(is: bool, of: Truth) -> Truth {
    if is {
        not(of)
    } else {
        of
    }
}

/// What an entry of a map says of an event: `field|modifiers: values`.
pub open spec fn entry(q: Asked, name: Text, f: Field) -> Truth {
    let ms = modifiers(f.modifiers@);
    let (v, how, n) = (field_of(q, name), reading(q, f), f.values@.len());
    let of = if has(ms, Modifier::Exists) {
        // `exists`: "a certain field has to exist or must not exist in a log event".
        said(is_there(v) == (f.values@[0].of == Scalar::Bool(true)))
    } else if n == 0 {
        // An empty list says what `null` does, with no modifier but `neq`.
        is_null(q, v)
    } else if has(ms, Modifier::All) {
        // `all`, where a list is else an OR: "This modifier changes this to *AND*."
        all(Seq::new(n, |i: int| some_values(q, v, f, how, i, i + 1)))
    } else {
        some_values(q, v, f, how, 0, n as int)
    };
    // `neq`: "The field is different from the specified values."
    turned_if(has(ms, Modifier::Neq), of)
}

/// What a product answers that is asked for something by this name, about these values: a truth
/// value, or that it stops the event or the run. Where Sigma does not say what a part of a rule
/// means, that is all there is to say of it, and nothing says that it answers the same twice.
pub open spec fn product_says(q: Asked, name: Text, about: Seq<Value>) -> May {
    |f: Fate<Truth>|
        exists|ask: Ask| #[trigger] is_asked(ask, name, about) && f == answered(q.env, ask)
}

/// Whether a product is asked that.
pub open spec fn is_asked(ask: Ask, name: Text, about: Seq<Value>) -> bool {
    ask.call.name == name && ask.args == about && ask.inputs == Seq::<Table>::empty()
}

/// The same by whatever name: a name is for a person.
pub open spec fn somebody_says(q: Asked, about: Seq<Value>) -> May {
    |f: Fate<Truth>| exists|name: Text| #[trigger] product_says(q, name, about)(f)
}

/// The event, as a product is shown it.
pub open spec fn event(q: Asked) -> Value {
    Value::Map(visible(q.row))
}

/// A value as a rule gives it, with nothing read into it; `None` for one that YAML reads as
/// something Sigma has no value for.
pub open spec fn as_given(of: Scalar) -> Option<Value> {
    match of {
        Scalar::Null => Some(Value::Missing),
        Scalar::Bool(is) => Some(Value::Bool(is)),
        Scalar::Text(text) => Some(Value::Str(text@)),
        Scalar::Unread => None,
        _ => Some(number_of(of)),
    }
}

/// The values that a rule gives.
pub open spec fn all_given(of: Seq<Given>) -> Seq<Value>
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        match as_given(of.last().of) {
            Some(v) => all_given(of.drop_last()).push(v),
            None => all_given(of.drop_last()),
        }
    }
}

/// An entry that says nothing the language defines: what it is about, its values and its
/// modifiers are what there is to ask a product.
pub open spec fn undefined(q: Asked, of: Value, values: Seq<Given>, ms: Seq<Word>) -> May {
    somebody_says(q, seq![of] + all_given(values) + ms.map_values(|m: Word| Value::Str(m.text@)))
}

/// Every value of the event, without the columns that are no part of it: keywords are searched
/// "across an entire event".
pub open spec fn event_values(q: Asked) -> Seq<Value> {
    leaves(Value::Map(q.row.filter(|c: (Text, Value)| !own(c.0))))
}

/// The keywords that some values stand for, each a text.
pub open spec fn keywords_in(values: Seq<Given>, ms: Seq<Modifier>, from: int, to: int) -> Several {
    |w: What|
        exists|i: int, u: What|
            from <= i < to && #[trigger] stands_for(values[i].of, ms, Reading::Flags)(u) && w
                == What::Text(as_syms(u))
}

/// Whether something can be searched for in an event: a text that has something, or a number.
pub open spec fn is_keyword(of: What) -> bool {
    match of {
        What::Text(p) => p.len() > 0,
        What::Number(_) => true,
        _ => false,
    }
}

/// Whether keywords say something that this language defines. A modifier that compares sizes,
/// asks for a field or turns the test is about a field, and a value with two readings of
/// `windash` would be one of six things.
pub open spec fn keywords_have_meaning(values: Seq<Given>, ms: Seq<Modifier>) -> bool {
    &&& values.len() > 0
    &&& !(has(ms, Modifier::Exists)) && !(has(ms, Modifier::Neq)) && !asks_size(ms)
    &&& forall|i: int|
        0 <= i < values.len() ==> {
            &&& readable((#[trigger] values[i]).of, ms, Reading::Flags)
            &&& !parts(values[i].of, ms)
        }
    &&& forall|i: int, w: What|
        0 <= i < values.len() && #[trigger] stands_for(values[i].of, ms, Reading::Flags)(w)
            ==> is_keyword(w)
}

/// Whether some value of the event has one of some keywords anywhere in it.
pub open spec fn anywhere(q: Asked, of: Several, exact: bool) -> bool {
    exists|i: int, w: What|
        0 <= i < event_values(q).len() && #[trigger] of(w) && (as_text(
            #[trigger] event_values(q)[i],
        ) matches Some(text) && is_like(
            text,
            open_end(open_start(as_syms(w))),
            case_of(q, of, exact),
        ))
}

/// How a product cuts a text into words: "Sigma does not say where a word of an event ends"
/// (`keyword_words`).
pub open spec fn cuts(q: Asked) -> Text {
    opentide_semantics::env::taken(
        q.env,
        opentide_semantics::module::Choice::Open(
            opentide_semantics::module::Open::<Text> {
                id: "sigma:keyword_words"@,
                candidates: None,
            },
        ),
    )
}

/// Whether some value of the event has one of some keywords as a word.
pub open spec fn as_word(q: Asked, of: Several, exact: bool) -> bool {
    let case = case_of(q, of, exact);
    exists|i: int, w: What|
        0 <= i < event_values(q).len() && #[trigger] of(w) && (as_text(
            #[trigger] event_values(q)[i],
        ) matches Some(text) && has_word(
            q.own,
            cuts(q),
            WordPart::Whole,
            fold(case, text),
            fold(case, text_in(as_syms(w))),
        ))
}

/// Whether a product is asked about the event and these keywords, each as a rule could write it.
pub open spec fn about_keywords(q: Asked, of: Several, about: Seq<Value>) -> bool {
    &&& about.len() > 0 && about[0] == event(q)
    &&& forall|i: int|
        0 < i < about.len() ==> ((#[trigger] about[i]) matches Value::Str(text) && of(
            What::Text(written(text)),
        ))
    &&& forall|w: What| #[trigger]
        of(w) ==> exists|i: int|
            0 < i < about.len() && ((#[trigger] about[i]) matches Value::Str(text) && w
                == What::Text(written(text)))
}

/// What a product says of the event and some keywords.
pub open spec fn product_finds(q: Asked, name: Text, of: Several) -> May {
    |f: Fate<Truth>|
        exists|about: Seq<Value>| #[trigger]
            about_keywords(q, of, about) && product_says(q, name, about)(f)
}

/// Whether the event has one of some keywords: "Sigma applies a keyword to the full log message
/// and does not say what a product does that has an event's fields and not that text, nor whether a
/// keyword may be a part of a word" (`keywords`). A keyword with a wildcard is no word that a
/// definition finds.
pub open spec fn one_keyword(q: Asked, of: Several, contains: bool, exact: bool) -> May {
    let n = answer(q, "keywords"@, 3);
    if n == 0 || n == 1 && contains {
        only(said(anywhere(q, of, exact)))
    } else if n == 1 {
        if forall|w: What| #[trigger] of(w) ==> is_plain(as_syms(w)) {
            only(said(as_word(q, of, exact)))
        } else {
            product_finds(q, "keyword in words"@, of)
        }
    } else {
        product_finds(q, "keyword in the log's text"@, of)
    }
}

/// What a list of keywords says of an event: one of them, or with `all` every one.
pub open spec fn keywords(q: Asked, values: Seq<Given>, ms: Seq<Modifier>) -> May {
    let (contains, exact) = (has(ms, Modifier::Contains), has(ms, Modifier::Cased));
    if has(ms, Modifier::All) {
        all_of(
            Seq::new(
                values.len(),
                |i: int| one_keyword(q, keywords_in(values, ms, i, i + 1), contains, exact),
            ),
        )
    } else {
        one_keyword(q, keywords_in(values, ms, 0, values.len() as int), contains, exact)
    }
}

/// What an entry of a map says: of its field, or with no name before its modifiers (`'|all'`) of
/// the whole event.
pub open spec fn entry_says(q: Asked, f: Field) -> May {
    let ms = modifiers(f.modifiers@);
    match f.name {
        Some(name) => if f.fault is None && has_meaning(f) {
            only(entry(q, name.text@, f))
        } else {
            undefined(q, field_of(q, name.text@), f.values@, f.modifiers@)
        },
        None => if f.fault is None && keywords_have_meaning(f.values@, ms) {
            keywords(q, f.values@, ms)
        } else {
            undefined(q, event(q), f.values@, f.modifiers@)
        },
    }
}

/// What a list of texts without a key says: "keywords", one of which is enough.
pub open spec fn list_says(q: Asked, values: Seq<Given>) -> May {
    if keywords_have_meaning(values, Seq::empty()) {
        keywords(q, values, Seq::empty())
    } else {
        undefined(q, event(q), values, Seq::empty())
    }
}

/// How deep the lists of a search may nest here. No rule comes near it. It is a limit of the
/// lowering and no part of Sigma: past it any answer is allowed, so the theorem says less there,
/// never something wrong.
pub open spec fn deepest_list() -> nat {
    4
}

/// How deep the operators of a condition may: a limit of the lowering and no part of Sigma. Past it
/// any answer is allowed, so the theorem says less there, never something wrong.
pub open spec fn deepest_operator() -> nat {
    12
}

/// What a search looks for: "All elements of a map are joined with a logical 'AND'", and "All map
/// items of a list are logically linked with 'OR'".
pub open spec fn search(q: Asked, of: Of, deep: nat) -> May
    decreases of,
{
    match of {
        Of::Every(_, fields) => all_of(Seq::new(fields@.len(), |i: int| entry_says(q, fields@[i]))),
        Of::Either(_, items) => if deep == deepest_list() && items@.len() > 1 {
            product_says(q, "search"@, seq![event(q)])
        } else {
            let below = if items@.len() > 1 {
                deep + 1
            } else {
                deep
            };
            any_of(
                Seq::new(
                    items@.len(),
                    |i: int|
                        if 0 <= i < items@.len() {
                            search(q, items@[i], below)
                        } else {
                            only(Truth::False)
                        },
                ),
            )
        },
        Of::Keywords(_, values) => list_says(q, values@),
        Of::Unread(_) => product_says(q, "search"@, seq![event(q)]),
    }
}

/// Whether a pattern reaches a search identifier: `*` is any run of characters, `them` is every
/// one, and one that starts with `_` is only reached by a pattern that does too. So `them` is all
/// "search identifiers not starting with an underscore `_`", within a filter too: there the
/// specification wins over pySigma, which takes those that do as well.
pub open spec fn reaches(pattern: Option<Text>, name: Text) -> bool {
    match pattern {
        None => !(name.len() > 0 && name[0] == '_'),
        Some(p) => wild(glob_tokens(encode_utf8(p)), encode_utf8(name)) && (name.len() > 0
            && name[0] == '_' ==> p.len() > 0 && p[0] == '_'),
    }
}

/// The pattern of `1 of ...`.
pub open spec fn pattern_of(pattern: Option<String>) -> Option<Text> {
    match pattern {
        Some(p) => Some(p@),
        None => None,
    }
}

/// The searches that a pattern reaches, by their places, in the order that the rule has them.
pub open spec fn reached(searches: Seq<Search>, pattern: Option<Text>) -> Seq<int>
    decreases searches.len(),
{
    if searches.len() == 0 {
        Seq::empty()
    } else {
        let before = reached(searches.drop_last(), pattern);
        if reaches(pattern, searches.last().name.text@) {
            before.push(searches.len() - 1)
        } else {
            before
        }
    }
}

/// The first search of a name.
pub open spec fn is_named(searches: Seq<Search>, name: Text, n: int) -> bool {
    &&& 0 <= n < searches.len() && searches[n].name.text@ == name
    &&& forall|i: int| 0 <= i < n ==> (#[trigger] searches[i]).name.text@ != name
}

/// What a search identifier stands for.
pub open spec fn named(q: Asked, searches: Seq<Search>, name: Text) -> May {
    if exists|n: int| is_named(searches, name, n) {
        search(q, searches[choose|n: int| is_named(searches, name, n)].of, 0)
    } else {
        product_says(q, name, seq![event(q)])
    }
}

/// Whether an expression is an operator over others.
pub open spec fn is_operator(of: Expr) -> bool {
    of is Or || of is And || of is Not
}

/// What an expression over the search identifiers says of an event.
pub open spec fn expression(q: Asked, searches: Seq<Search>, of: Expr, deep: nat) -> May
    decreases of,
{
    if is_operator(of) && deep >= deepest_operator() {
        product_says(q, "condition"@, seq![event(q)])
    } else {
        match of {
            Expr::Or(_, parts) => any_of(
                Seq::new(
                    parts@.len(),
                    |i: int|
                        if 0 <= i < parts@.len() {
                            expression(q, searches, parts@[i], deep + 1)
                        } else {
                            only(Truth::False)
                        },
                ),
            ),
            Expr::And(_, parts) => all_of(
                Seq::new(
                    parts@.len(),
                    |i: int|
                        if 0 <= i < parts@.len() {
                            expression(q, searches, parts@[i], deep + 1)
                        } else {
                            only(Truth::True)
                        },
                ),
            ),
            Expr::Not(_, part) => not_of(expression(q, searches, *part, deep + 1)),
            Expr::Name(name) => named(q, searches, name.text@),
            Expr::Selector { every, pattern, .. } => {
                let found = reached(searches, pattern_of(pattern));
                let says = found.map_values(|n: int| search(q, searches[n].of, 0));
                if found.len() == 0 {
                    product_says(
                        q,
                        match pattern_of(pattern) {
                            Some(p) => p,
                            None => "them"@,
                        },
                        seq![event(q)],
                    )
                } else if every {
                    all_of(says)
                } else {
                    any_of(says)
                }
            },
            Expr::Unread(_) => product_says(q, "condition"@, seq![event(q)]),
        }
    }
}

/// How many searches an expression stands for, each as often as it is named.
pub open spec fn stands_for_many(searches: Seq<Search>, of: Expr) -> nat
    decreases of,
{
    match of {
        Expr::Or(_, parts) | Expr::And(_, parts) => sum_of(
            Seq::new(
                parts@.len(),
                |i: int|
                    if 0 <= i < parts@.len() {
                        stands_for_many(searches, parts@[i])
                    } else {
                        0
                    },
            ),
        ),
        Expr::Not(_, part) => stands_for_many(searches, *part),
        Expr::Selector { pattern, .. } => reached(searches, pattern_of(pattern)).len(),
        Expr::Name(_) => 1,
        Expr::Unread(_) => 0,
    }
}

/// The sum of some numbers.
pub open spec fn sum_of(of: Seq<nat>) -> nat
    decreases of.len(),
{
    if of.len() == 0 {
        0
    } else {
        sum_of(of.drop_last()) + of.last()
    }
}

/// How many searches the conditions of a rule and of the filters for it may stand for here,
/// together. No rule comes near it. It is a limit of the lowering and no part of Sigma: past it any
/// answer is allowed, so the theorem says less there, never something wrong.
pub open spec fn most_searches() -> nat {
    2_000
}

/// How many searches some conditions stand for.
pub open spec fn all_stand_for(searches: Seq<Search>, conditions: Seq<Condition>) -> nat {
    sum_of(conditions.map_values(|c: Condition| stands_for_many(searches, c.expr)))
}

/// Whether a rule and the filters for it stand for more. Each filter is in the plan of each
/// condition of the rule, so what it stands for counts once for each.
pub open spec fn too_many(of: Detection, filters: Seq<Filter>) -> bool {
    let conditions = of.conditions.of@;
    let copies: nat = if conditions.len() == 0 {
        1
    } else {
        conditions.len()
    };
    let theirs = filters.map_values(|f: Filter| all_stand_for(f.searches@, f.conditions.of@));
    all_stand_for(of.searches@, conditions) + copies * sum_of(theirs) > most_searches()
}

/// What a condition says of an event.
pub open spec fn condition(q: Asked, searches: Seq<Search>, all: Seq<Condition>, i: int) -> May {
    expression(q, searches, all[i].expr, 0)
}

/// The text of a word that need not be there.
pub open spec fn text_of(of: Option<Word>) -> Option<Text> {
    match of {
        Some(word) => Some(word.text@),
        None => None,
    }
}

/// Whether a filter's log source is that of a rule, or a wider one.
pub open spec fn covers(filter: Logsource, rule: Logsource) -> bool {
    &&& filter.category is Some ==> text_of(filter.category) == text_of(rule.category)
    &&& filter.product is Some ==> text_of(filter.product) == text_of(rule.product)
    &&& filter.service is Some ==> text_of(filter.service) == text_of(rule.service)
}

/// Whether a character is a brace, which a UUID may stand between.
pub open spec fn is_brace(c: char) -> bool {
    c == '{' || c == '}'
}

/// A text without the braces at its ends.
pub open spec fn unbraced(text: Text) -> Text
    decreases text.len(),
{
    if text.len() > 0 && is_brace(text[0]) {
        unbraced(text.skip(1))
    } else if text.len() > 0 && is_brace(text.last()) {
        unbraced(text.drop_last())
    } else {
        text
    }
}

/// A hexadecimal digit in lower case; any other character as it is.
pub open spec fn lower_hex(c: char) -> char {
    if 'A' <= c <= 'F' {
        ((c as u8 + 32) as u8) as char
    } else {
        c
    }
}

/// A text without its hyphens, its hexadecimal digits in lower case.
pub open spec fn unhyphened(text: Text) -> Text
    decreases text.len(),
{
    if text.len() == 0 {
        Seq::empty()
    } else if text.last() == '-' {
        unhyphened(text.drop_last())
    } else {
        unhyphened(text.drop_last()).push(lower_hex(text.last()))
    }
}

/// Whether a character is a hexadecimal digit in lower case.
pub open spec fn is_hex(c: char) -> bool {
    '0' <= c <= '9' || 'a' <= c <= 'f'
}

/// The UUID that a text writes, as its 32 digits in lower case. pySigma reads ids with
/// `uuid.UUID`, which drops the braces at the ends and then every `-`, and takes the digits in
/// either case. It also takes `urn:`, `uuid:`, `0x`, `_`, a sign, spaces at the ends and digits
/// outside ASCII, which are not read here: such an id is only that of a rule that writes the same.
pub open spec fn uuid_of(text: Text) -> Option<Text> {
    let digits = unhyphened(unbraced(text));
    if digits.len() == 32 && forall|i: int| 0 <= i < digits.len() ==> is_hex(#[trigger] digits[i]) {
        Some(digits)
    } else {
        None
    }
}

/// Whether two texts are the id of one rule: the same text, or the same UUID, which is what
/// pySigma compares.
pub open spec fn same_id(one: Text, other: Text) -> bool {
    one == other || uuid_of(one) is Some && uuid_of(one) == uuid_of(other)
}

/// Whether a word is the id or the name of a rule. A name is compared as it is written.
pub open spec fn calls(word: Word, rule: Document) -> bool {
    ||| text_of(rule.id) matches Some(id) && same_id(word.text@, id)
    ||| text_of(rule.name) == Some(word.text@)
}

/// Whether a filter is for a rule: its `rules` "refers to one or multiple Sigma rules where to add
/// the filter", or is `any`.
pub open spec fn is_for(filter: Filter, rule: Document, source: Logsource) -> bool {
    covers(filter.logsource, source) && (filter.rules matches Some(rules) ==> exists|i: int|
        0 <= i < rules@.len() && calls(#[trigger] rules@[i], rule))
}

/// Those of some filters that are for a rule, in their order.
pub open spec fn filters_for(all: Seq<Filter>, rule: Document, source: Logsource) -> Seq<Filter> {
    all.filter(|f: Filter| is_for(f, rule, source))
}

/// What a condition of a filter says of an event. Nobody says what an aggregation is in one.
pub open spec fn filter_condition(q: Asked, f: Filter, i: int) -> May {
    if f.conditions.of@[i].aggregation is Some {
        product_says(q, "aggregation"@, seq![event(q)])
    } else {
        condition(q, f.searches@, f.conditions.of@, i)
    }
}

/// What a filter says of an event: its condition. The specification says only that `rules` are
/// those "where to add the filter"; pySigma writes `(rule) and (filter)`. No source says how a list
/// of conditions of a filter joins, and pySigma refuses even a list of one, which is
/// read as its condition here: several, like none, are a question to the product.
pub open spec fn filter_says(q: Asked, f: Filter) -> May {
    if f.conditions.of@.len() == 1 {
        filter_condition(q, f, 0)
    } else {
        somebody_says(q, seq![event(q)])
    }
}

/// Whether a part of a log source can be a part of a source's name.
pub open spec fn can_name(part: Option<Word>) -> bool {
    part matches Some(word) ==> {
        let text = word.text@;
        &&& text.len() > 0
        &&& !text.contains('*')
        &&& forall|i: int|
            0 <= i < text.len() - 1 ==> !(#[trigger] text[i] == ':' && text[i + 1] == ':')
    }
}

/// The name of the source of events that has these parts, `*` for one that a rule leaves out.
pub open spec fn source_named(product: Text, category: Text, service: Text) -> Text {
    product + "::"@ + category + "::"@ + service
}

/// A part of a source's name.
pub open spec fn part_named(of: Option<Word>) -> Text {
    match of {
        Some(word) => word.text@,
        None => "*"@,
    }
}

/// The sources that a rule's log source names: "product::category::service of its log source", and
/// for the category `registry_event` of Windows also "the four that the taxonomy cuts it into".
/// `None` where it names none of the three, or something that no source can be called.
pub open spec fn sources(of: Logsource) -> Option<Seq<Text>> {
    let (product, service) = (part_named(of.product), part_named(of.service));
    let whole = source_named(product, part_named(of.category), service);
    if of.product is None && of.category is None && of.service is None {
        None
    } else if !can_name(of.product) || !can_name(of.category) || !can_name(of.service)
        || product.len() > 0 && product[0] == '-' {
        None
    } else if product == "windows"@ && part_named(of.category) == "registry_event"@ {
        Some(
            seq![
                whole,
                source_named(product, "registry_add"@, service),
                source_named(product, "registry_delete"@, service),
                source_named(product, "registry_set"@, service),
                source_named(product, "registry_rename"@, service),
            ],
        )
    } else {
        Some(seq![whole])
    }
}

/// What makes an event one that a condition of a rule finds: the condition itself, then each
/// filter, all of which have to be so. Where nobody can say which events the log source is, that
/// is one more thing to ask. Of a rule that is too large to be lowered with its filters, one
/// question stands for the condition and all of them. An aggregation of the condition is not in
/// this: `detection::is_found` has it, over the events that this finds.
pub open spec fn finds(q: Asked, of: Detection, filters: Seq<Filter>, i: int) -> May {
    let all = of.conditions.of@;
    let many = too_many(of, filters);
    let own = if many || all.len() == 0 {
        product_says(q, "condition"@, seq![event(q)])
    } else {
        condition(q, of.searches@, all, i)
    };
    let source = if sources(of.logsource) is None {
        seq![product_says(q, "logsource"@, seq![event(q)])]
    } else {
        Seq::empty()
    };
    let theirs = if many {
        Seq::empty()
    } else {
        filters.map_values(|f: Filter| filter_says(q, f))
    };
    all_of(source + seq![own] + theirs)
}

} // verus!
