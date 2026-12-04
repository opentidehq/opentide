//! Writing a model as YAML: serde-saphyr's serializer, YAML 1.2. A string
//! that would read back as another type (`true`, `null`, `12`, `.inf`) is
//! quoted, so [`super::load`] reads back the same value.

use serde::Serialize;
use vstd::prelude::*;

use crate::chars::chars_of;

/// Why a value could not be written.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error("{0}")]
pub struct DumpError(String);

/// `value` as one YAML document, fields in declaration order.
pub fn to_yaml<T: Serialize>(value: &T) -> Result<String, DumpError> {
    serde_saphyr::to_string(value).map_err(|error| DumpError(error.to_string()))
}

verus! {

/// The hexadecimal digit for `d`, upper case: `0`-`9`, `A`-`F`.
pub open spec fn hex_char(d: nat) -> char {
    if d < 10 {
        (0x30 + d) as u8 as char
    } else {
        (0x41 + d - 10) as u8 as char
    }
}

/// The value of a hexadecimal digit as YAML reads one, either case.
pub open spec fn hex_value(c: char) -> Option<nat> {
    if '0' <= c <= '9' {
        Some((c as u32 - 0x30) as nat)
    } else if 'A' <= c <= 'F' {
        Some((c as u32 - 0x41 + 10) as nat)
    } else if 'a' <= c <= 'f' {
        Some((c as u32 - 0x61 + 10) as nat)
    } else {
        None
    }
}

/// The number hexadecimal `digits` write, most significant first; `None`
/// when one is not a digit.
pub open spec fn hex_read(digits: Seq<char>) -> Option<nat>
    decreases digits.len(),
{
    if digits.len() == 0 {
        Some(0)
    } else {
        match (hex_read(digits.drop_last()), hex_value(digits.last())) {
            (Some(high), Some(low)) => Some(high * 16 + low),
            _ => None,
        }
    }
}

/// What a YAML double-quoted scalar reads for the escape `\c` (one letter):
/// the character it stands for, as a code point. `x`, `u` and `U` are the
/// escapes that take digits, not this one.
pub open spec fn short_escape(c: char) -> Option<u32> {
    if c == '0' {
        Some(0)
    } else if c == 'a' {
        Some(7)
    } else if c == 'b' {
        Some(8)
    } else if c == 't' || c == '\t' {
        Some(9)
    } else if c == 'n' {
        Some(10)
    } else if c == 'v' {
        Some(0xb)
    } else if c == 'f' {
        Some(0xc)
    } else if c == 'r' {
        Some(0xd)
    } else if c == 'e' {
        Some(0x1b)
    } else if c == ' ' {
        Some(0x20)
    } else if c == '"' {
        Some(0x22)
    } else if c == '/' {
        Some(0x2f)
    } else if c == '\\' {
        Some(0x5c)
    } else if c == 'N' {
        Some(0x85)
    } else if c == '_' {
        Some(0xa0)
    } else if c == 'L' {
        Some(0x2028)
    } else if c == 'P' {
        Some(0x2029)
    } else {
        None
    }
}

/// How many digits the escape `\c` takes: `x` two, `u` four, `U` eight.
pub open spec fn escape_digits(c: char) -> Option<nat> {
    if c == 'x' {
        Some(2)
    } else if c == 'u' {
        Some(4)
    } else if c == 'U' {
        Some(8)
    } else {
        None
    }
}

/// A character a double-quoted scalar may hold as it is: not the quote or
/// the backslash, and not a control character other than the tab (a line break
/// would fold).
pub open spec fn raw_ok(c: char) -> bool {
    c != '"' && c != '\\' && (c as u32 >= 0x20 || c == '\t')
}

/// A code point a hexadecimal escape may name: a scalar value.
pub open spec fn scalar(v: nat) -> bool {
    v < 0x11_0000 && !(0xD800 <= v <= 0xDFFF)
}

/// How a YAML 1.2 double-quoted scalar's body is read (a decoder: YAML 1.2,
/// 5.7 and 7.3.1), from the text after the opening quote: the code points up
/// to the first quote that is not escaped, and how many characters that took,
/// the closing quote included. `None` when no quote ends it, an escape is
/// not one YAML has, or a character may not be written bare.
pub open spec fn yaml_read(text: Seq<char>) -> Option<(Seq<u32>, nat)>
    decreases text.len(),
{
    if text.len() == 0 {
        None
    } else if text[0] == '"' {
        Some((Seq::empty(), 1))
    } else if text[0] == '\\' {
        if text.len() < 2 {
            None
        } else if short_escape(text[1]) is Some {
            match yaml_read(text.skip(2)) {
                Some((rest, used)) => Some((seq![short_escape(text[1]).unwrap()] + rest, used + 2)),
                None => None,
            }
        } else if escape_digits(text[1]) is Some {
            let n = escape_digits(text[1]).unwrap();
            if text.len() < 2 + n {
                None
            } else {
                match (hex_read(text.subrange(2, (2 + n) as int)), yaml_read(text.skip((2 + n) as int))) {
                    (Some(v), Some((rest, used))) => if scalar(v) {
                        Some((seq![v as u32] + rest, used + 2 + n))
                    } else {
                        None
                    },
                    _ => None,
                }
            }
        } else {
            None
        }
    } else if raw_ok(text[0]) {
        match yaml_read(text.skip(1)) {
            Some((rest, used)) => Some((seq![text[0] as u32] + rest, used + 1)),
            None => None,
        }
    } else {
        None
    }
}

/// What the writer puts for `c`.
pub open spec fn yaml_escape(c: char) -> Seq<char> {
    if c == '"' {
        seq!['\\', '"']
    } else if c == '\\' {
        seq!['\\', '\\']
    } else if c == '\0' {
        seq!['\\', '0']
    } else if c == '\u{7}' {
        seq!['\\', 'a']
    } else if c == '\u{8}' {
        seq!['\\', 'b']
    } else if c == '\t' {
        seq!['\\', 't']
    } else if c == '\n' {
        seq!['\\', 'n']
    } else if c == '\u{b}' {
        seq!['\\', 'v']
    } else if c == '\u{c}' {
        seq!['\\', 'f']
    } else if c == '\r' {
        seq!['\\', 'r']
    } else if c == '\u{1b}' {
        seq!['\\', 'e']
    } else if c == '\u{85}' {
        seq!['\\', 'N']
    } else if c == '\u{2028}' {
        seq!['\\', 'L']
    } else if c == '\u{2029}' {
        seq!['\\', 'P']
    } else if c <= '\u{1f}' || ('\u{7f}' <= c <= '\u{9f}') {
        seq![
            '\\',
            'x',
            hex_char((c as u32 / 16) as nat),
            hex_char((c as u32 % 16) as nat),
        ]
    } else if c == '\u{feff}' || c == '\u{fffe}' || c == '\u{ffff}' {
        seq![
            '\\',
            'u',
            hex_char((c as u32 / 4096) as nat),
            hex_char((c as u32 / 256 % 16) as nat),
            hex_char((c as u32 / 16 % 16) as nat),
            hex_char((c as u32 % 16) as nat),
        ]
    } else {
        seq![c]
    }
}

/// The body of the scalar of `text`: each character escaped.
pub open spec fn yaml_body(text: Seq<char>) -> Seq<char>
    decreases text.len(),
{
    if text.len() == 0 {
        Seq::empty()
    } else {
        yaml_escape(text[0]) + yaml_body(text.skip(1))
    }
}

/// A character YAML 1.2 prints as it is (`c-printable`, 5.1).
pub open spec fn printable(c: char) -> bool {
    c == '\t' || c == '\n' || c == '\r' || ('\u{20}' <= c <= '\u{7e}') || c == '\u{85}' || (
    '\u{a0}' <= c <= '\u{d7ff}') || ('\u{e000}' <= c <= '\u{fffd}') || c >= '\u{10000}'
}

/// A digit written reads back as its value.
proof fn lemma_hex_char(d: nat)
    requires
        d < 16,
    ensures
        hex_value(hex_char(d)) == Some(d),
{
}

/// Two digits of a number below 256, as `\x` writes them, read back as it.
proof fn lemma_hex2(v: u32)
    requires
        v < 256,
    ensures
        hex_read(seq![hex_char((v / 16) as nat), hex_char((v % 16) as nat)]) == Some(v as nat),
{
    let hi = (v / 16) as nat;
    let lo = (v % 16) as nat;
    lemma_hex_char(hi);
    lemma_hex_char(lo);
    let digits = seq![hex_char(hi), hex_char(lo)];
    assert(digits.drop_last() =~= seq![hex_char(hi)]);
    assert(seq![hex_char(hi)].drop_last() =~= Seq::<char>::empty());
    reveal_with_fuel(hex_read, 3);
    assert(hex_read(seq![hex_char(hi)]) == Some(hi));
}

/// Four digits of a number below 65536, as `\u` writes them, read back as it.
proof fn lemma_hex4(v: u32)
    requires
        v < 65536,
    ensures
        hex_read(
            seq![
                hex_char((v / 4096) as nat),
                hex_char((v / 256 % 16) as nat),
                hex_char((v / 16 % 16) as nat),
                hex_char((v % 16) as nat),
            ],
        ) == Some(v as nat),
{
    let d3 = (v / 4096) as nat;
    let d2 = (v / 256 % 16) as nat;
    let d1 = (v / 16 % 16) as nat;
    let d0 = (v % 16) as nat;
    lemma_hex_char(d3);
    lemma_hex_char(d2);
    lemma_hex_char(d1);
    lemma_hex_char(d0);
    let digits = seq![hex_char(d3), hex_char(d2), hex_char(d1), hex_char(d0)];
    reveal_with_fuel(hex_read, 5);
    assert(digits.drop_last() =~= seq![hex_char(d3), hex_char(d2), hex_char(d1)]);
    assert(digits.drop_last().drop_last() =~= seq![hex_char(d3), hex_char(d2)]);
    assert(digits.drop_last().drop_last().drop_last() =~= seq![hex_char(d3)]);
    assert(digits.drop_last().drop_last().drop_last().drop_last() =~= Seq::<char>::empty());
    assert(d3 * 4096 + d2 * 256 + d1 * 16 + d0 == v) by (nonlinear_arith)
        requires
            d3 == v / 4096,
            d2 == v / 256 % 16,
            d1 == v / 16 % 16,
            d0 == v % 16,
            v < 65536,
    ;
    assert(((d3 * 16 + d2) * 16 + d1) * 16 + d0 == d3 * 4096 + d2 * 256 + d1 * 16 + d0) by (nonlinear_arith);
}

} // verus!

verus! {

/// One character more: its escape follows the body so far.
proof fn lemma_yaml_body_push(text: Seq<char>, c: char)
    ensures
        yaml_body(text.push(c)) == yaml_body(text) + yaml_escape(c),
    decreases text.len(),
{
    reveal_with_fuel(yaml_body, 2);
    if text.len() == 0 {
        assert(text.push(c).skip(1) =~= Seq::<char>::empty());
        assert(text.push(c)[0] == c);
        assert(yaml_escape(c) + Seq::<char>::empty() =~= yaml_escape(c));
    } else {
        assert(text.push(c).skip(1) =~= text.skip(1).push(c));
        lemma_yaml_body_push(text.skip(1), c);
        assert(text.push(c)[0] == text[0]);
        assert(yaml_escape(text[0]) + (yaml_body(text.skip(1)) + yaml_escape(c)) =~= (yaml_escape(
            text[0],
        ) + yaml_body(text.skip(1))) + yaml_escape(c));
    }
}

/// The code points of `text`.
pub open spec fn points(text: Seq<char>) -> Seq<u32> {
    text.map_values(|c: char| c as u32)
}

/// What one character's escape reads back as, at the front of any text that
/// goes on as `after`: the character, and the escape's length.
proof fn lemma_yaml_read_escape(c: char, after: Seq<char>, rest: Seq<u32>, used: nat)
    requires
        yaml_read(after) == Some((rest, used)),
    ensures
        yaml_read(yaml_escape(c) + after) == Some((seq![c as u32] + rest, used + yaml_escape(c).len())),
{
    reveal_with_fuel(yaml_read, 2);
    let e = yaml_escape(c);
    let t = e + after;
    assert(e.len() >= 1);
    if e.len() == 1 {
        assert(e =~= seq![c]);
        assert(t[0] == c);
        assert(t.skip(1) =~= after);
        assert(raw_ok(c));
    } else if e.len() == 2 {
        assert(t[0] == '\\');
        assert(t[1] == e[1]);
        assert(t.skip(2) =~= after);
        assert(short_escape(e[1]) == Some(c as u32));
    } else if e.len() == 4 {
        assert(t[0] == '\\');
        assert(t[1] == 'x');
        assert(short_escape('x') is None);
        assert(escape_digits('x') == Some(2nat));
        assert(t.subrange(2, 4) =~= seq![hex_char((c as u32 / 16) as nat), hex_char((c as u32 % 16) as nat)]);
        assert(t.skip(4) =~= after);
        lemma_hex2(c as u32);
        assert(scalar(c as u32 as nat));
    } else {
        assert(e.len() == 6);
        assert(t[0] == '\\');
        assert(t[1] == 'u');
        assert(short_escape('u') is None);
        assert(escape_digits('u') == Some(4nat));
        assert(t.subrange(2, 6) =~= seq![
            hex_char((c as u32 / 4096) as nat),
            hex_char((c as u32 / 256 % 16) as nat),
            hex_char((c as u32 / 16 % 16) as nat),
            hex_char((c as u32 % 16) as nat),
        ]);
        assert(t.skip(6) =~= after);
        lemma_hex4(c as u32);
        assert(scalar(c as u32 as nat));
    }
}

/// The body is read back as the text, and ends where the closing quote is,
/// whatever follows it.
proof fn lemma_yaml_read_body(text: Seq<char>, rest: Seq<char>)
    ensures
        yaml_read(yaml_body(text) + seq!['"'] + rest) == Some(
            (points(text), yaml_body(text).len() + 1),
        ),
    decreases text.len(),
{
    reveal_with_fuel(yaml_read, 2);
    reveal_with_fuel(yaml_body, 2);
    if text.len() == 0 {
        assert(yaml_body(text) =~= Seq::<char>::empty());
        assert((seq!['"'] + rest)[0] == '"');
        assert(points(text) =~= Seq::<u32>::empty());
    } else {
        let tail = text.skip(1);
        lemma_yaml_read_body(tail, rest);
        let after = yaml_body(tail) + seq!['"'] + rest;
        lemma_yaml_read_escape(text[0], after, points(tail), yaml_body(tail).len() + 1);
        assert(yaml_body(text) + seq!['"'] + rest =~= yaml_escape(text[0]) + after);
        assert(points(text) =~= seq![text[0] as u32] + points(tail));
        assert(yaml_body(text).len() == yaml_escape(text[0]).len() + yaml_body(tail).len());
    }
}

/// The escape of `c` is printable, and holds no line break.
proof fn lemma_yaml_escape_printable(c: char)
    ensures
        forall|i: int| 0 <= i < yaml_escape(c).len() ==> printable(#[trigger] yaml_escape(c)[i]),
{
    broadcast use vstd::utf8::char_is_scalar;

    let e = yaml_escape(c);
    assert forall|i: int| 0 <= i < e.len() implies printable(#[trigger] e[i]) by {
        if e.len() == 4 {
            assert(e[2] == hex_char((c as u32 / 16) as nat));
            assert(e[3] == hex_char((c as u32 % 16) as nat));
        }
        if e.len() == 6 {
            assert(e[2] == hex_char((c as u32 / 4096) as nat));
            assert(e[3] == hex_char((c as u32 / 256 % 16) as nat));
            assert(e[4] == hex_char((c as u32 / 16 % 16) as nat));
            assert(e[5] == hex_char((c as u32 % 16) as nat));
        }
    }
}

/// Every character the body holds is printable.
proof fn lemma_yaml_body_printable(text: Seq<char>)
    ensures
        forall|i: int| 0 <= i < yaml_body(text).len() ==> printable(#[trigger] yaml_body(text)[i]),
    decreases text.len(),
{
    reveal_with_fuel(yaml_body, 2);
    if text.len() > 0 {
        lemma_yaml_body_printable(text.skip(1));
        lemma_yaml_escape_printable(text[0]);
        let e = yaml_escape(text[0]);
        let t = yaml_body(text.skip(1));
        assert forall|i: int| 0 <= i < yaml_body(text).len() implies printable(
            #[trigger] yaml_body(text)[i],
        ) by {
            assert(yaml_body(text) =~= e + t);
            if i >= e.len() {
                assert((e + t)[i] == t[i - e.len()]);
            } else {
                assert((e + t)[i] == e[i]);
            }
        }
    }
}

/// The digit of `d`, upper case.
#[expect(
    clippy::cast_possible_truncation,
    reason = "the digit is below 16, which the contract requires"
)]
fn hex(d: u32) -> (r: char)
    requires
        d < 16,
    ensures
        r == hex_char(d as nat),
{
    if d < 10 {
        (b'0' + d as u8) as char
    } else {
        (b'A' + (d - 10) as u8) as char
    }
}

/// `ch` as the writer puts it, at the end of `out`.
#[expect(
    clippy::manual_range_contains,
    clippy::semicolon_if_nothing_returned,
    reason = "Verus reads the comparisons as written, and expands the proof block to a statement"
)]
fn push_escape(out: &mut String, ch: char)
    ensures
        final(out)@ == old(out)@ + yaml_escape(ch),
{
    let ghost start = out@;
    if ch == '"' {
        out.push('\\');
        out.push('"');
    } else if ch == '\\' {
        out.push('\\');
        out.push('\\');
    } else if ch == '\0' {
        out.push('\\');
        out.push('0');
    } else if ch == '\u{7}' {
        out.push('\\');
        out.push('a');
    } else if ch == '\u{8}' {
        out.push('\\');
        out.push('b');
    } else if ch == '\t' {
        out.push('\\');
        out.push('t');
    } else if ch == '\n' {
        out.push('\\');
        out.push('n');
    } else if ch == '\u{b}' {
        out.push('\\');
        out.push('v');
    } else if ch == '\u{c}' {
        out.push('\\');
        out.push('f');
    } else if ch == '\r' {
        out.push('\\');
        out.push('r');
    } else if ch == '\u{1b}' {
        out.push('\\');
        out.push('e');
    } else if ch == '\u{85}' {
        out.push('\\');
        out.push('N');
    } else if ch == '\u{2028}' {
        out.push('\\');
        out.push('L');
    } else if ch == '\u{2029}' {
        out.push('\\');
        out.push('P');
    } else if ch <= '\u{1f}' || ('\u{7f}' <= ch && ch <= '\u{9f}') {
        let v = ch as u32;
        out.push('\\');
        out.push('x');
        out.push(hex(v / 16));
        out.push(hex(v % 16));
    } else if ch == '\u{feff}' || ch == '\u{fffe}' || ch == '\u{ffff}' {
        let v = ch as u32;
        out.push('\\');
        out.push('u');
        out.push(hex(v / 4096));
        out.push(hex(v / 256 % 16));
        out.push(hex(v / 16 % 16));
        out.push(hex(v % 16));
    } else {
        out.push(ch);
    }
    proof {
        assert(out@ =~= start + yaml_escape(ch));
    }
}

/// `text` as a YAML double-quoted scalar, which [`super::load`] reads back as
/// `text`: `"` and `\\` escaped, every character YAML does not allow as is
/// (control characters, line separators, the byte-order mark) written as
/// an escape, and everything else as it is, in UTF-8. Proved against
/// `yaml_read`, a decoder for YAML 1.2's double-quoted scalars: the output is
/// `"`, the body, `"`; read from after the first `"` it gives `text`'s code
/// points and ends at the last character; every character of it is
/// `c-printable`.
pub fn double_quoted(text: &str) -> (r: String)
    ensures
        r@ == seq!['"'] + yaml_body(text@) + seq!['"'],
        yaml_read(r@.skip(1)) == Some((points(text@), (r@.len() - 1) as nat)),
        forall|i: int| 0 <= i < r@.len() ==> printable(#[trigger] r@[i]),
{
    let chars = chars_of(text);
    let mut out = String::new();
    out.push('"');
    let mut i = 0;
    while i < chars.len()
        invariant
            0 <= i <= chars@.len(),
            chars@ == text@,
            out@ == seq!['"'] + yaml_body(chars@.take(i as int)),
        decreases chars.len() - i,
    {
        let ch = chars[i];
        proof {
            let before = chars@.take(i as int);
            assert(chars@.take(i as int + 1) =~= before.push(ch));
            lemma_yaml_body_push(before, ch);
            assert(seq!['"'] + (yaml_body(before) + yaml_escape(ch)) =~= (seq!['"'] + yaml_body(
                before,
            )) + yaml_escape(ch));
        }
        push_escape(&mut out, ch);
        i += 1;
    }
    out.push('"');
    proof {
        assert(chars@.take(chars@.len() as int) =~= chars@);
        let body = yaml_body(text@);
        assert(out@ =~= seq!['"'] + body + seq!['"']);
        lemma_yaml_read_body(text@, Seq::empty());
        assert((body + seq!['"'] + Seq::<char>::empty()) =~= out@.skip(1));
        lemma_yaml_body_printable(text@);
        assert forall|j: int| 0 <= j < out@.len() implies printable(#[trigger] out@[j]) by {
            if j > 0 && j < out@.len() - 1 {
                assert(out@[j] == body[j - 1]);
            }
        }
    }
    out
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::node::load;
    use crate::tree::Value;

    #[test]
    fn strings_that_look_like_other_types_read_back_as_strings() {
        let texts = [
            "yes",
            "true",
            "True",
            "null",
            "~",
            "",
            "12",
            "0x1f",
            "0o17",
            "1.5",
            ".inf",
            "-.inf",
            ".nan",
            "1e3",
            "2026-01-01",
            "<<",
            "=",
            "a: b",
            "- x",
            "#c",
            " lead",
            "it's",
            "line\nbreak",
        ];
        let yaml = to_yaml(&texts).unwrap();
        let document = load(&yaml).unwrap();
        let Value::Seq(items) = document.root_node().unwrap().value() else {
            panic!("{yaml}")
        };
        let back: Vec<&str> = items.iter().map(|n| n.as_str().unwrap()).collect();
        assert_eq!(back, texts, "{yaml}");
    }

    #[test]
    fn a_double_quoted_scalar_reads_back_as_its_text() {
        let texts = [
            "plain",
            "a: \u{e9} — 😀",
            "quote \" and \\ back",
            "line\nbreak\ttab\r",
            "\u{0}\u{1}\u{7}\u{1b}\u{7f}\u{85}\u{9f}\u{a0}",
            "\u{2028}\u{2029}\u{feff}\u{fffe}",
            "",
        ];
        for text in texts {
            let quoted = double_quoted(text);
            let document = load(&quoted).unwrap();
            assert_eq!(
                document.root_node().unwrap().as_str(),
                Some(text),
                "{quoted}"
            );
        }
        assert_eq!(double_quoted("a: \u{e9}"), "\"a: \u{e9}\"");
        assert_eq!(double_quoted("x\u{7f}\"\n"), "\"x\\x7F\\\"\\n\"");
    }

    /// `yaml_read` is a hand-written decoder: every character, alone and
    /// between others, goes through the real loader too.
    #[test]
    fn every_character_reads_back_through_the_loader() {
        let codes = (0..0x3000_u32)
            .chain((0x3000..0x11_0000).step_by(251))
            .chain([
                0xD7FF, 0xE000, 0xFEFF, 0xFFFD, 0xFFFE, 0xFFFF, 0x1_0000, 0x10_FFFF,
            ]);
        for code in codes {
            let Some(ch) = char::from_u32(code) else {
                continue;
            };
            let text = format!("a{ch}b");
            let quoted = double_quoted(&text);
            let document = load(&quoted).unwrap_or_else(|e| panic!("{code:#x}: {e:?}"));
            assert_eq!(
                document.root_node().unwrap().as_str(),
                Some(text.as_str()),
                "{code:#x}"
            );
        }
    }

    #[test]
    fn each_character_with_a_short_escape_takes_it() {
        // #1614: YAML's one-letter escapes, not the `\xNN` or `\uNNNN` form
        // the range arms would write (which would read back the same).
        for (ch, escape) in [
            ('\0', "\\0"),
            ('\u{7}', "\\a"),
            ('\u{8}', "\\b"),
            ('\t', "\\t"),
            ('\n', "\\n"),
            ('\u{b}', "\\v"),
            ('\u{c}', "\\f"),
            ('\r', "\\r"),
            ('\u{1b}', "\\e"),
            ('\u{85}', "\\N"),
            ('\u{2028}', "\\L"),
            ('\u{2029}', "\\P"),
            ('\u{1}', "\\x01"),
            ('\u{9f}', "\\x9F"),
            ('\u{feff}', "\\uFEFF"),
        ] {
            assert_eq!(
                double_quoted(&ch.to_string()),
                format!("\"{escape}\""),
                "{:04X}",
                u32::from(ch)
            );
        }
    }

    #[test]
    fn floats_read_back_equal() {
        let floats = [0.5, 1e16, 1.0, -0.0, f64::INFINITY, f64::NEG_INFINITY, 1e-7];
        let yaml = to_yaml(&floats).unwrap();
        let document = load(&yaml).unwrap();
        let Value::Seq(items) = document.root_node().unwrap().value() else {
            panic!("{yaml}")
        };
        for (item, float) in items.iter().zip(floats) {
            match item.value() {
                Value::Float(back) => assert_eq!(back.to_bits(), float.to_bits(), "{yaml}"),
                ref other => panic!("{other:?} in {yaml}"),
            }
        }
    }
}
