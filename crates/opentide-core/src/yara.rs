//! YARA text, as the HarfangLab compiler (opentide-compile) and the language
//! server's assembled rule (opentide-analysis) both write it: one copy, so the
//! payload a deploy sends and the rule the editor checks cannot drift apart.
//!
//! Proved with Verus (#2606, `.agents/skills/verus/SKILL.md`): for every text,
//! [`escape_string`] writes `escaped`, which is a well-formed string body
//! (`yara_body`: no raw control character, no `"` or `\` that is not an
//! escape) and which YARA reads back (`yara_unescape`) as the text without
//! its `\r` (`drop_cr`) (`cargo xtask verify`). A normal build erases the
//! specs and proofs.

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

#[cfg(verus_keep_ghost)]
use crate::text::hex_digit;
use crate::text::hex_digit_exec;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::char::is_ascii_control;

/// `text` as the inside of a YARA string literal (a `meta` value):
/// `\` and `"` escaped, `\n` and `\t` as those escapes, and every other ASCII
/// control character as `\xNN`, so no raw control character reaches the
/// rule (#1939). A `\r` is dropped, as `escape_yara_string` dropped it, so its
/// payload does not change, and the same text with CRLF or LF line endings
/// writes the same rule.
/// Characters outside ASCII are kept as they are (YARA reads UTF-8).
#[must_use]
#[verus_spec(out =>
    ensures
        out@ == escaped(text@),
        yara_body(out@),
        yara_unescape(out@) == drop_cr(text@),
)]
#[expect(
    clippy::while_let_loop,
    reason = "Verus has no `while let`: the loop carries its invariants"
)]
pub fn escape_string(text: &str) -> String {
    proof_decl! { let ghost t = text@; }
    let mut out = String::new();
    let mut chars = text.chars();
    proof_decl! { let ghost mut i: int = 0; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= t.len(),
            chars.remaining() == t.skip(i),
            out@ == escaped(t.take(i)),
            yara_body(out@),
            yara_unescape(out@) == drop_cr(t.take(i)),
        ensures
            i == t.len(),
        decreases t.len() - i,
    ))]
    loop {
        let Some(c) = chars.next() else {
            proof! { assert(t.take(i) =~= t); }
            break;
        };
        proof! {
            assert(c == t[i]);
            assert(t.take(i + 1).drop_last() =~= t.take(i));
            lemma_escape_char(c);
            lemma_body_concat(out@, escape_char(c));
            reveal_with_fuel(drop_cr, 2);
            assert(seq![c].drop_last() =~= Seq::<char>::empty());
            assert(t.take(i + 1).last() == c);
            if c == '\r' {
                assert(drop_cr(seq![c]) =~= seq![]);
            } else {
                assert(drop_cr(seq![c]) =~= seq![c]);
            }
        }
        proof_decl! { let ghost before = out@; }
        if c == '\\' {
            out.push('\\');
            out.push('\\');
        } else if c == '"' {
            out.push('\\');
            out.push('"');
        } else if c == '\n' {
            out.push('\\');
            out.push('n');
        } else if c == '\t' {
            out.push('\\');
            out.push('t');
        } else if c == '\r' {
        } else if c.is_ascii_control() {
            let v = c as u32;
            out.push('\\');
            out.push('x');
            #[expect(
                clippy::cast_possible_truncation,
                reason = "an ASCII control character is below 128"
            )]
            let high = (v / 16) as u8;
            let low = (v % 16) as u8;
            out.push(hex_digit_exec(high));
            out.push(hex_digit_exec(low));
        } else {
            out.push(c);
        }
        proof! {
            assert(out@ =~= before + escape_char(c));
            i = i + 1;
        };
    }
    proof! { assert(t.take(i) =~= t); }
    out
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// Whether `c` is a hex digit YARA reads in `\xNN`, and its value.
pub open spec fn hex_value(c: char) -> Option<u8> {
    if '0' <= c && c <= '9' {
        Some(((c as u32) - 48) as u8)
    } else if 'a' <= c && c <= 'f' {
        Some(((c as u32) - 87) as u8)
    } else if 'A' <= c && c <= 'F' {
        Some(((c as u32) - 55) as u8)
    } else {
        None
    }
}

/// How [`escape_string`] writes one character.
pub open spec fn escape_char(c: char) -> Seq<char> {
    if c == '\\' {
        seq!['\\', '\\']
    } else if c == '"' {
        seq!['\\', '"']
    } else if c == '\n' {
        seq!['\\', 'n']
    } else if c == '\t' {
        seq!['\\', 't']
    } else if c == '\r' {
        seq![]
    } else if is_ascii_control(c) {
        seq!['\\', 'x', hex_digit(((c as u32) / 16) as u8), hex_digit(((c as u32) % 16) as u8)]
    } else {
        seq![c]
    }
}

/// `t` escaped: each character written by [`escape_char`], in order.
pub open spec fn escaped(t: Seq<char>) -> Seq<char>
    decreases t.len(),
{
    if t.len() == 0 {
        seq![]
    } else {
        escaped(t.drop_last()) + escape_char(t.last())
    }
}

/// `t` without its `\r`.
pub open spec fn drop_cr(t: Seq<char>) -> Seq<char>
    decreases t.len(),
{
    if t.len() == 0 {
        seq![]
    } else if t.last() == '\r' {
        drop_cr(t.drop_last())
    } else {
        drop_cr(t.drop_last()).push(t.last())
    }
}

/// Whether `s` is the inside of a YARA string literal that YARA reads to its
/// end, and only to its end, with the `"` that follows it: a run of plain
/// characters (never `"`, `\` or an ASCII control character) and the escapes
/// `\\`, `\"`, `\n`, `\t` and `\xNN`. No character of the text can close the
/// literal early or start another token (#1939).
pub open spec fn yara_body(s: Seq<char>) -> bool
    decreases s.len(),
{
    if s.len() == 0 {
        true
    } else if s[0] == '\\' {
        s.len() >= 2 && if s[1] == '\\' || s[1] == '"' || s[1] == 'n' || s[1] == 't' {
            yara_body(s.skip(2))
        } else {
            s[1] == 'x' && s.len() >= 4 && hex_value(s[2]) is Some && hex_value(s[3]) is Some
                && yara_body(s.skip(4))
        }
    } else {
        s[0] != '"' && !is_ascii_control(s[0]) && yara_body(s.skip(1))
    }
}

/// The text YARA reads from a string literal's inside `s`: each escape read
/// as the character it stands for, every other character as itself.
pub open spec fn yara_unescape(s: Seq<char>) -> Seq<char>
    decreases s.len(),
{
    if s.len() == 0 {
        seq![]
    } else if s[0] == '\\' && s.len() >= 2 && (s[1] == '\\' || s[1] == '"') {
        seq![s[1]] + yara_unescape(s.skip(2))
    } else if s[0] == '\\' && s.len() >= 2 && s[1] == 'n' {
        seq!['\n'] + yara_unescape(s.skip(2))
    } else if s[0] == '\\' && s.len() >= 2 && s[1] == 't' {
        seq!['\t'] + yara_unescape(s.skip(2))
    } else if s[0] == '\\' && s.len() >= 4 && s[1] == 'x' && hex_value(s[2]) is Some && hex_value(
        s[3],
    ) is Some {
        seq![((hex_value(s[2])->0 * 16 + hex_value(s[3])->0) as u8) as char] + yara_unescape(
            s.skip(4),
        )
    } else {
        seq![s[0]] + yara_unescape(s.skip(1))
    }
}

/// A body followed by a body is a body, and YARA reads the two in turn.
proof fn lemma_body_concat(a: Seq<char>, b: Seq<char>)
    requires
        yara_body(a),
        yara_body(b),
    ensures
        yara_body(a + b),
        yara_unescape(a + b) == yara_unescape(a) + yara_unescape(b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(yara_unescape(a) =~= seq![]);
        assert(seq![] + yara_unescape(b) =~= yara_unescape(b));
    } else {
        let n: int = if a[0] != '\\' {
            1
        } else if a[1] == 'x' {
            4
        } else {
            2
        };
        assert((a + b).skip(n) =~= a.skip(n) + b);
        assert((a + b)[0] == a[0]);
        if n >= 2 {
            assert((a + b)[1] == a[1]);
        }
        if n == 4 {
            assert((a + b)[2] == a[2] && (a + b)[3] == a[3]);
        }
        lemma_body_concat(a.skip(n), b);
        let head = yara_unescape(a).take(1);
        assert(yara_unescape(a) =~= head + yara_unescape(a.skip(n)));
        assert(yara_unescape(a + b) =~= head + yara_unescape(a.skip(n) + b));
        assert(head + (yara_unescape(a.skip(n)) + yara_unescape(b)) =~= (head + yara_unescape(
            a.skip(n),
        )) + yara_unescape(b));
    }
}

/// The digits of a byte: two hex digits YARA reads back as the byte.
proof fn lemma_hex_digits(v: u32)
    requires
        v < 256,
    ensures
        hex_value(hex_digit((v / 16) as u8)) == Some((v / 16) as u8),
        hex_value(hex_digit((v % 16) as u8)) == Some((v % 16) as u8),
        (((v / 16) as u8) * 16 + ((v % 16) as u8)) as u8 == v as u8,
{
}

/// One character's escape is a body that YARA reads as the character, or as
/// nothing for a `\r`.
proof fn lemma_escape_char(c: char)
    ensures
        yara_body(escape_char(c)),
        yara_unescape(escape_char(c)) == drop_cr(seq![c]),
{
    reveal_with_fuel(yara_body, 3);
    reveal_with_fuel(yara_unescape, 3);
    reveal_with_fuel(drop_cr, 2);
    let e = escape_char(c);
    assert(seq![c].drop_last() =~= Seq::<char>::empty());
    assert(drop_cr(Seq::<char>::empty()) =~= seq![]);
    if c == '\r' {
        assert(e =~= seq![]);
    } else if c == '\\' || c == '"' || c == '\n' || c == '\t' {
        assert(e.skip(2) =~= seq![]);
        assert(yara_unescape(e) =~= seq![c]);
    } else if is_ascii_control(c) {
        let v = c as u32;
        lemma_hex_digits(v);
        assert(e.skip(4) =~= seq![]);
        assert(hex_value(e[2]) is Some && hex_value(e[3]) is Some);
        assert(yara_body(e));
        assert(((v as u8) as char) == c);
        assert(yara_unescape(e) =~= seq![c]);
    } else {
        assert(e.skip(1) =~= seq![]);
        assert(yara_unescape(e) =~= seq![c]);
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn escapes_quotes_backslashes_and_control_characters() {
        assert_eq!(escape_string("a\"b\\c\nd\r"), "a\\\"b\\\\c\\nd");
        assert_eq!(escape_string("a\tb"), "a\\tb");
        assert_eq!(escape_string("\0\u{1}\u{1b}\u{7f}"), "\\x00\\x01\\x1b\\x7f");
        assert_eq!(escape_string("crlf\r\nline"), "crlf\\nline");
        assert_eq!(escape_string("é 😀 \u{85}"), "é 😀 \u{85}");
    }
}
