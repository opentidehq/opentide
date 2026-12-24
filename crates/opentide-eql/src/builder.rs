//! The checks Elasticsearch's EQL builder makes after its grammar accepts a query
//! (`LogicalPlanBuilder`, `AbstractBuilder`), on the typed AST: string escapes, keyword and
//! category case, literal wildcards, function names and arity, sequence and sample shapes
//! (`by`, `maxspan`, `runs`, `until`, join keys, missing events), and pipes.

use crate::ast;
use crate::check::range;
use crate::nav::{first_child_span, span, text};
use crate::syntax::SyntaxNode;
use crate::{Catalog, KEYWORD_WORDS, MAX_RUNS, MAX_SAMPLE_QUERIES, MAX_SEQUENCE_QUERIES};
use opentide_core::{ByteSpan, Diagnostic, Severity, codes, suggest};
use opentide_parse::ast::AstNode;
#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::is_char_value;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// Whether a subquery opens with `![` (a missing event) rather than `[`.
fn opens_missing(subquery: &ast::Subquery) -> bool {
    subquery.l_brack_token().is_none() && subquery.open().is_some()
}

/// Whether a term's subquery opens with `![`.
fn is_missing_term(subquery: Option<ast::Subquery>) -> bool {
    subquery.is_some_and(|s| opens_missing(&s))
}

pub(crate) fn check_string(node: &ast::String, source: &str, out: &mut Vec<Diagnostic>) {
    let node = node.syntax();
    let t = text(node, source);
    let message = if t.starts_with('\'') {
        Some("use double quotes [\"] for string literals, not single quotes [']")
    } else if t.starts_with('?') {
        Some(
            "`?\"` and `?'` are not raw strings in Elasticsearch EQL; use triple double quotes [\"\"\"]",
        )
    } else {
        None
    };
    // Elasticsearch's lexer has no token for these, so they fail to parse.
    if let Some(message) = message {
        out.push(Diagnostic::error(
            codes::EQL_PARSE_ERROR,
            message,
            range(source, span(node)),
        ));
        return;
    }
    if t.starts_with("\"\"\"") {
        return;
    }
    // `"…"` accepts only these escapes; anything else fails the lexer: the
    // first invalid one is `bad_escape`'s (#2670).
    // The node's span walks its tokens: taken only for a finding.
    match bad_escape(t.as_bytes()) {
        None => {}
        // Elasticsearch refuses a surrogate (`\u{D800}`) and a value past
        // `10FFFF`; `string_value` decodes neither, so the regex checks
        // would skip the string (#2591).
        Some(BadEscape::NotAChar(i, close)) => {
            let h = crate::cut(t, i + 3, close);
            let at = span(node).start + i;
            out.push(Diagnostic::error(
                codes::EQL_PARSE_ERROR,
                format!(
                    "invalid escape `\\u{{{h}}}`: not a Unicode character (a surrogate, D800 to DFFF, or past 10FFFF)"
                ),
                range(source, ByteSpan::new(at, at + 4 + h.len())),
            ));
        }
        Some(BadEscape::Escape(i)) => {
            let at = span(node).start + i;
            // The escaped character may be several bytes (`\é`): the span and the message
            // take all of it, and end on a char boundary (#2670).
            let end = escaped_end(t, i);
            let escaped = crate::cut(t, i + 1, end);
            out.push(Diagnostic::error(
                codes::EQL_PARSE_ERROR,
                format!(
                    "invalid escape `\\{escaped}`: EQL strings accept \\b \\t \\n \\f \\r \\\" \\' \\\\ and \\u{{2-8 hex}}; use `\\\\` or a triple-quoted string"
                ),
                range(source, ByteSpan::new(at, at + 1 + escaped.len())),
            ));
        }
    }
}

/// Where the character the `\` at byte `i` of `t` escapes ends: past its last
/// byte, read from its lead byte; `t`'s length when byte `i` is not a `\` before
/// the last byte.
///
/// Proved (#2670): on a char boundary of `t` and inside it, past the escaped
/// character's first byte, so a span that ends there never splits a
/// character (`opentide_spec::lemma_char_end`).
#[verus_spec(r =>
    ensures
        r <= t.spec_bytes().len(),
        vstd::utf8::is_char_boundary(t.spec_bytes(), r as int),
        i + 1 < t.spec_bytes().len() && t.spec_bytes()[i as int] == 92u8 ==> i + 1 < r,
)]
pub(crate) fn escaped_end(t: &str, i: usize) -> usize {
    let b = t.as_bytes();
    proof! {
        vstd::utf8::encode_utf8_valid_utf8(t@);
        vstd::utf8::is_char_boundary_start_end_of_seq(b@);
    }
    if i >= b.len() || i + 1 >= b.len() || b[i] != b'\\' {
        return b.len();
    }
    proof! {
        // A `\` is no continuation byte: it starts a one-byte character.
        vstd::utf8::is_char_boundary_iff_not_is_continuation_byte(b@, i as int);
        opentide_spec::lemma_char_end(b@, i as int);
        opentide_spec::lemma_char_end(b@, i + 1);
    }
    let lead = b[i + 1];
    let width = if lead < 0x80 {
        1
    } else if lead < 0xe0 {
        2
    } else if lead < 0xf0 {
        3
    } else {
        4
    };
    i + 1 + width
}

/// An invalid escape in an EQL string.
#[verus_verify]
pub(crate) enum BadEscape {
    /// A `\` (at this byte) that starts no escape the lexer takes.
    Escape(usize),
    /// A `\u{h}` (its `\` and its `}`) whose `h` names no Unicode character.
    NotAChar(usize, usize),
}

/// Whether `\` escapes `b` alone.
#[verus_spec(r => ensures r == simple(b))]
fn is_simple(b: u8) -> bool {
    b == b'b'
        || b == b't'
        || b == b'n'
        || b == b'f'
        || b == b'r'
        || b == b'"'
        || b == b'\''
        || b == b'\\'
}

/// A hex digit's value, or `None`.
#[verus_spec(r =>
    ensures
        r is Some <==> is_hex(b),
        r matches Some(digit) ==> digit as nat == hex_digit(b) && digit < 16,
)]
fn hex(b: u8) -> Option<u32> {
    match b {
        b'0'..=b'9' => Some(u32::from(b - b'0')),
        b'A'..=b'F' => Some(u32::from(b - b'A') + 10),
        b'a'..=b'f' => Some(u32::from(b - b'a') + 10),
        _ => None,
    }
}

/// The `}` of the `\u{h}` escape whose `\` is at byte `at` of `token`, and
/// the character it stands for; `None` when it does not have that form or
/// `h` names no Unicode character.
///
/// Proved (#2670): `Some` exactly for the escapes `first_bad` accepts, with
/// the character whose value is `h` read as hex: the decoder and the check
/// read one escape alike.
#[verus_spec(r =>
    ensures
        r is Some <==> (at + 1 < token@.len() && digits_ok(token@, at as int) && is_char_value(
            hex_value(token@.subrange(at + 3, brace(token@, at + 3)->Some_0)),
        )),
        r matches Some((close, c)) ==> brace(token@, at + 3) == Some(close as int) && c as u32
            as nat == hex_value(token@.subrange(at + 3, close as int)),
)]
pub(crate) fn unicode_escape(token: &[u8], at: usize) -> Option<(usize, char)> {
    if at >= token.len() || token.len() - at < 2 {
        return None;
    }
    match unicode_digits(token, at) {
        Some((close, value)) => match value {
            0..=0xD7FF | 0xE000..=0x0010_FFFF => {
                Some((close, char::from_u32(value).unwrap_or('\u{FFFD}')))
            }
            _ => None,
        },
        None => None,
    }
}

/// The `}` and the value of the `\u{h}` escape whose `\` is at `at`; `None`
/// when it does not have that form.
#[expect(
    clippy::question_mark,
    reason = "the proof block sits in the else branch of the `let`"
)]
#[verus_spec(r =>
    requires
        at + 1 < token@.len(),
    ensures
        r is Some <==> digits_ok(token@, at as int),
        r matches Some((close, value)) ==> brace(token@, at + 3) == Some(close as int) && value
            as nat == hex_value(token@.subrange(at + 3, close as int)),
)]
fn unicode_digits(token: &[u8], at: usize) -> Option<(usize, u32)> {
    let len = token.len();
    if at + 2 >= len || token[at + 2] != b'{' {
        return None;
    }
    let start = at + 3;
    let mut close = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == token@.len(),
            start <= close <= len,
            brace(token@, start as int) == brace(token@, close as int),
        decreases len - close,
    ))]
    while close < len && token[close] != b'}' {
        close += 1;
    }
    if close >= len {
        proof! {
            assert(brace(token@, close as int) is None);
        }
        return None;
    }
    proof! {
        assert(brace(token@, close as int) == Some(close as int));
    }
    if close - start < 2 || close - start > 8 {
        return None;
    }
    let mut value: u32 = 0;
    let mut pos = start;
    proof! {
        assert(token@.subrange(start as int, start as int) =~= Seq::<u8>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == token@.len(),
            start == at + 3,
            start <= pos <= close < len,
            close - start <= 8,
            brace(token@, start as int) == Some(close as int),
            forall|m: int| start <= m < pos ==> #[trigger] is_hex(token@[m]),
            value as nat == hex_value(token@.subrange(start as int, pos as int)),
            value < pow16((pos - start) as nat),
        decreases close - pos,
    ))]
    while pos < close {
        let Some(digit) = hex(token[pos]) else {
            proof! {
                assert(!is_hex(token@[pos as int]));
            }
            return None;
        };
        proof! {
            assert(token@.subrange(start as int, pos + 1).drop_last() =~= token@.subrange(
                start as int,
                pos as int,
            ));
            assert(pow16((pos + 1 - start) as nat) == 16 * pow16((pos - start) as nat));
            lemma_pow16_bound((pos - start) as nat);
        }
        value = value * 16 + digit;
        pos += 1;
    }
    Some((close, value))
}

/// Where the first invalid escape of a `"…"` EQL token is, and which.
///
/// Proved (#2670): [`first_bad`] from byte 1, the one reading that both
/// [`check_string`] and `regex::string_value` take.
#[verus_spec(r =>
    ensures
        match r {
            None => first_bad(t@, 1) is None,
            Some(BadEscape::Escape(i)) => first_bad(t@, 1) == Some((i as int, None::<int>)),
            Some(BadEscape::NotAChar(i, c)) => first_bad(t@, 1) == Some((i as int, Some(c as int))),
        },
)]
pub(crate) fn bad_escape(t: &[u8]) -> Option<BadEscape> {
    let len = t.len();
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == t@.len(),
            1 <= i,
            first_bad(t@, 1) == first_bad(t@, i as int),
        decreases len - i,
    ))]
    while i < len && len - i > 1 {
        if t[i] == b'\\' {
            let next = t[i + 1];
            if is_simple(next) {
                i += 2;
            } else if next == b'u' {
                match unicode_digits(t, i) {
                    Some((c, v)) => {
                        if v < 0xD800 || matches!(v, 0xE000..=0x0010_FFFF) {
                            i += 2;
                        } else {
                            return Some(BadEscape::NotAChar(i, c));
                        }
                    }
                    None => {
                        return Some(BadEscape::Escape(i));
                    }
                }
            } else {
                return Some(BadEscape::Escape(i));
            }
        } else {
            i += 1;
        }
    }
    None
}

/// `raw`'s bytes from `from` to `to`, for a `from` on a char boundary and an
/// ASCII byte at `to`: `str::split_at` twice, at two char boundaries.
#[verus_spec(r =>
    requires
        from <= to < raw.spec_bytes().len(),
        vstd::utf8::is_char_boundary(raw.spec_bytes(), from as int),
        raw.spec_bytes()[to as int] < 0x80u8,
    ensures
        r.spec_bytes() == raw.spec_bytes().subrange(from as int, to as int),
)]
fn plain_run(raw: &str, from: usize, to: usize) -> &str {
    proof! {
        vstd::utf8::encode_utf8_valid_utf8(raw@);
        vstd::utf8::valid_utf8_split(raw.spec_bytes(), from as int);
    }
    let tail = raw.split_at(from).1;
    proof! {
        let ghost b = raw.spec_bytes();
        assert(tail.spec_bytes()[(to - from) as int] == b[to as int]);
        vstd::utf8::is_char_boundary_iff_not_is_continuation_byte(
            tail.spec_bytes(),
            (to - from) as int,
        );
    }
    let r = tail.split_at(to - from).0;
    proof! {
        assert(r.spec_bytes() =~= raw.spec_bytes().subrange(from as int, to as int));
    }
    r
}

/// The character a `\` before `b` stands for.
#[verus_spec(c => requires simple(b), ensures c as u32 == named(b) as u32)]
fn named_char(b: u8) -> char {
    match b {
        b'b' => '\u{8}',
        b't' => '\t',
        b'n' => '\n',
        b'f' => '\u{c}',
        b'r' => '\r',
        b'"' => '"',
        b'\'' => '\'',
        _ => '\\',
    }
}

/// The value of a `"…"` EQL token (its quotes included), each escape
/// decoded as Elasticsearch's lexer reads it; `None` for any other text.
///
/// Proved (#2927): no panic; `Some` exactly when the token is quoted and
/// `value_from` from byte 1 is, with its bytes. By `lemma_value_check` that
/// is exactly when `first_bad` finds no invalid escape and no escape takes
/// the closing quote (`lands`; not proved here: the lexer's guarantee that
/// every token it closes lands): the value and the check's finding come
/// from one reading. Plain text between escapes
/// is copied as the token's own bytes, in one `push_str` per run.
#[expect(
    clippy::too_many_lines,
    reason = "the proof blocks between the steps are most of it (#2927)"
)]
#[verus_spec(r =>
    ensures
        r matches Some(s) ==> quoted(raw.spec_bytes()) && value_from(raw.spec_bytes(), 1) == Some(
            vstd::utf8::encode_utf8(s@),
        ),
        r is None ==> !quoted(raw.spec_bytes()) || value_from(raw.spec_bytes(), 1) is None,
)]
pub(crate) fn quoted_value(raw: &str) -> Option<String> {
    let t = raw.as_bytes();
    let len = t.len();
    if len < 2 || t[0] != b'"' || t[len - 1] != b'"' {
        return None;
    }
    proof! {
        vstd::utf8::encode_utf8_valid_utf8(raw@);
        opentide_spec::lemma_ascii_char(t@, 0);
        assert(vstd::utf8::encode_utf8(Seq::<char>::empty()) =~= Seq::<u8>::empty());
        assert(t@.subrange(1, 1) =~= Seq::<u8>::empty());
    }
    let mut out = String::with_capacity(len);
    let mut i: usize = 1;
    let mut run: usize = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t@ == raw.spec_bytes(),
            len == t@.len(),
            quoted(t@),
            vstd::utf8::valid_utf8(t@),
            1 <= run <= i <= len,
            vstd::utf8::is_char_boundary(t@, run as int),
            value_from(t@, 1) == after(
                vstd::utf8::encode_utf8(out@) + t@.subrange(run as int, i as int),
                value_from(t@, i as int),
            ),
        decreases len - i,
    ))]
    while i < len - 1 {
        proof_decl! { let ghost before = out@; }
        if t[i] == b'\\' {
            let plain = plain_run(raw, run, i);
            out.push_str(plain);
            proof! {
                vstd::utf8::encode_utf8_concat(before, plain@);
                assert(out@ == before + plain@);
                assert(plain.spec_bytes() == t@.subrange(run as int, i as int));
            }
            proof_decl! { let ghost flushed = out@; }
            let next = t[i + 1];
            if is_simple(next) {
                let c = named_char(next);
                out.push(c);
                proof! {
                    vstd::utf8::encode_utf8_push(flushed, c);
                    opentide_spec::lemma_encode_scalar(c);
                    assert(vstd::utf8::encode_scalar(c as u32) =~= seq![named(next)]);
                    opentide_spec::lemma_ascii_char(t@, i + 1);
                    assert(t@.subrange(i + 2, i + 2) =~= Seq::<u8>::empty());
                    assert(vstd::utf8::encode_utf8(out@) + Seq::<u8>::empty() =~= vstd::utf8::encode_utf8(out@));
                    lemma_after_after(
                        vstd::utf8::encode_utf8(flushed),
                        seq![named(next)],
                        value_from(t@, i + 2),
                    );
                }
                i += 2;
            } else if next == b'u' {
                match unicode_escape(t, i) {
                    Some((close, c)) => {
                        out.push(c);
                        proof! {
                            lemma_brace(t@, i + 3);
                            vstd::utf8::encode_utf8_push(flushed, c);
                            opentide_spec::lemma_ascii_char(t@, close as int);
                            assert(t@.subrange(close + 1, close + 1) =~= Seq::<u8>::empty());
                            assert(vstd::utf8::encode_utf8(out@) + Seq::<u8>::empty() =~= vstd::utf8::encode_utf8(out@));
                            lemma_after_after(
                                vstd::utf8::encode_utf8(flushed),
                                vstd::utf8::encode_scalar(c as u32),
                                value_from(t@, close + 1),
                            );
                        }
                        i = close + 1;
                    }
                    None => {
                        return None;
                    }
                }
            } else {
                return None;
            }
            run = i;
        } else {
            proof! {
                lemma_after_after(
                    vstd::utf8::encode_utf8(out@) + t@.subrange(run as int, i as int),
                    seq![t@[i as int]],
                    value_from(t@, i + 1),
                );
                assert(vstd::utf8::encode_utf8(out@) + t@.subrange(run as int, i + 1) =~= (
                vstd::utf8::encode_utf8(out@) + t@.subrange(run as int, i as int)) + seq![
                    t@[i as int],
                ]);
            }
            i += 1;
        }
    }
    if i != len - 1 {
        return None;
    }
    proof_decl! { let ghost before = out@; }
    let plain = plain_run(raw, run, len - 1);
    out.push_str(plain);
    proof! {
        vstd::utf8::encode_utf8_concat(before, plain@);
        assert(plain.spec_bytes() == t@.subrange(run as int, len - 1));
        assert(vstd::utf8::encode_utf8(before) + t@.subrange(run as int, len - 1) + Seq::<u8>::empty()
            =~= vstd::utf8::encode_utf8(out@));
    }
    Some(out)
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The bytes `\` escapes alone in a `"…"` EQL string: `b t n f r " ' \`.
pub(crate) open spec fn simple(b: u8) -> bool {
    b == 98u8 || b == 116u8 || b == 110u8 || b == 102u8 || b == 114u8 || b == 34u8 || b == 39u8
        || b == 92u8
}

/// An ASCII hex digit.
pub(crate) open spec fn is_hex(b: u8) -> bool {
    (48u8 <= b <= 57u8) || (65u8 <= b <= 70u8) || (97u8 <= b <= 102u8)
}

/// A hex digit's value.
pub(crate) open spec fn hex_digit(b: u8) -> nat {
    if b <= 57u8 {
        (b - 48u8) as nat
    } else if b <= 70u8 {
        (b - 55u8) as nat
    } else {
        (b - 87u8) as nat
    }
}

/// The value of hex digits, most significant first.
pub(crate) open spec fn hex_value(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        hex_value(s.drop_last()) * 16 + hex_digit(s.last())
    }
}

/// `16` to the `n`.
pub(crate) open spec fn pow16(n: nat) -> nat
    decreases n,
{
    if n == 0 {
        1
    } else {
        16 * pow16((n - 1) as nat)
    }
}

/// The first `}` of `t` from byte `j`.
pub(crate) open spec fn brace(t: Seq<u8>, j: int) -> Option<int>
    decreases t.len() - j,
{
    if j < 0 || j >= t.len() {
        None
    } else if t[j] == 125u8 {
        Some(j)
    } else {
        brace(t, j + 1)
    }
}

/// The `\u` escape whose `\` is at `i` has the form `\u{h}`: `h` up to the
/// first `}`, 2 to 8 hex digits.
pub(crate) open spec fn digits_ok(t: Seq<u8>, i: int) -> bool {
    &&& i + 2 < t.len() && t[i + 2] == 123u8
    &&& brace(t, i + 3) matches Some(c) && 2 <= c - (i + 3) <= 8 && forall|k: int|
        i + 3 <= k < c ==> #[trigger] is_hex(t[k])
}

/// The first invalid escape of a `"…"` token `t` (its quotes included),
/// read from byte `i` as Elasticsearch's lexer reads it: a `\` takes one of
/// `b t n f r " ' \`, or `u{h}` with 2 to 8 hex digits that name a Unicode
/// character; the last byte, the closing quote, starts none. The `\`'s
/// index, and for a `\u{h}` that names no character, its `}`'s.
pub(crate) open spec fn first_bad(t: Seq<u8>, i: int) -> Option<(int, Option<int>)>
    decreases t.len() - i,
{
    if i < 0 || i + 1 >= t.len() {
        None
    } else if t[i] == 92u8 {
        if simple(t[i + 1]) {
            first_bad(t, i + 2)
        } else if t[i + 1] == 117u8 && digits_ok(t, i) {
            let c = brace(t, i + 3)->Some_0;
            if is_char_value(hex_value(t.subrange(i + 3, c))) {
                first_bad(t, i + 2)
            } else {
                Some((i, Some(c)))
            }
        } else {
            Some((i, None))
        }
    } else {
        first_bad(t, i + 1)
    }
}

/// `16` to at most seven is at most `16^7`.
proof fn lemma_pow16_bound(n: nat)
    requires
        n <= 7,
    ensures
        pow16(n) <= 268435456,
    decreases n,
{
    reveal_with_fuel(pow16, 8);
    if n == 0 {
    } else if n == 1 {
    } else if n == 2 {
    } else if n == 3 {
    } else if n == 4 {
    } else if n == 5 {
    } else if n == 6 {
    } else {
    }
}

/// The byte a `\` before `b` stands for in a `"…"` EQL string, for the `b`
/// that `simple` names: `\b` backspace, `\t` tab, `\n` line feed, `\f` form
/// feed, `\r` carriage return; `"`, `'` and `\` stand for themselves.
pub(crate) open spec fn named(b: u8) -> u8 {
    if b == 98u8 {
        8u8
    } else if b == 116u8 {
        9u8
    } else if b == 110u8 {
        10u8
    } else if b == 102u8 {
        12u8
    } else if b == 114u8 {
        13u8
    } else {
        b
    }
}

/// `p` before the bytes of `o`, `None` for `None`.
pub(crate) open spec fn after(p: Seq<u8>, o: Option<Seq<u8>>) -> Option<Seq<u8>> {
    match o {
        Some(s) => Some(p + s),
        None => None,
    }
}

/// The UTF-8 bytes of the value of the `"…"` token `t` read from byte `i` to
/// its last byte (the closing quote), each escape decoded as `first_bad`
/// reads it: a `simple` escape is its `named` byte, a `\u{h}` is the UTF-8
/// bytes of the character whose value is `h`, any other byte is itself.
/// `None` at an escape `first_bad` refuses, or when an escape takes the
/// closing quote (the read runs past the last byte).
pub(crate) open spec fn value_from(t: Seq<u8>, i: int) -> Option<Seq<u8>>
    decreases t.len() - i via value_from_decreases
{
    if i < 0 || i + 1 > t.len() {
        None
    } else if i + 1 == t.len() {
        Some(Seq::empty())
    } else if t[i] == 92u8 {
        if simple(t[i + 1]) {
            after(seq![named(t[i + 1])], value_from(t, i + 2))
        } else if t[i + 1] == 117u8 && digits_ok(t, i) {
            let c = brace(t, i + 3)->Some_0;
            let v = hex_value(t.subrange(i + 3, c));
            if is_char_value(v) {
                after(vstd::utf8::encode_scalar(v as u32), value_from(t, c + 1))
            } else {
                None
            }
        } else {
            None
        }
    } else {
        after(seq![t[i]], value_from(t, i + 1))
    }
}

/// Whether the escapes of `t`, read from byte `i` as `value_from` steps
/// over them, end on its last byte: no escape takes the closing quote. The
/// lexer closes a string at the first quote no escape takes, so each of its
/// `"…"` tokens lands.
pub(crate) open spec fn lands(t: Seq<u8>, i: int) -> bool
    decreases t.len() - i via lands_decreases
{
    if i < 0 || i + 1 > t.len() {
        false
    } else if i + 1 == t.len() {
        true
    } else if t[i] == 92u8 && simple(t[i + 1]) {
        lands(t, i + 2)
    } else if t[i] == 92u8 && t[i + 1] == 117u8 && digits_ok(t, i) {
        lands(t, brace(t, i + 3)->Some_0 + 1)
    } else if t[i] == 92u8 {
        false
    } else {
        lands(t, i + 1)
    }
}

/// A `}` that `brace` finds from `j` is a `}` of `t`, at or after `j`.
proof fn lemma_brace(t: Seq<u8>, j: int)
    ensures
        brace(t, j) matches Some(c) ==> j <= c < t.len() && t[c] == 125u8,
    decreases t.len() - j,
{
    if 0 <= j < t.len() && t[j] != 125u8 {
        lemma_brace(t, j + 1);
    }
}

#[via_fn]
proof fn value_from_decreases(t: Seq<u8>, i: int) {
    lemma_brace(t, i + 3);
}

#[via_fn]
proof fn lands_decreases(t: Seq<u8>, i: int) {
    lemma_brace(t, i + 3);
}

/// No `\` from `a` to `b`: `first_bad` reads on from `b`.
proof fn lemma_first_bad_skip(t: Seq<u8>, a: int, b: int)
    requires
        0 <= a <= b <= t.len(),
        forall|k: int| a <= k < b ==> t[k] != 92u8,
    ensures
        first_bad(t, a) == first_bad(t, b),
    decreases b - a,
{
    if a < b && a + 1 < t.len() {
        lemma_first_bad_skip(t, a + 1, b);
    }
}

/// `value_from` is `Some` exactly when `first_bad` finds no invalid escape
/// and the escapes land on the closing quote: the decoder and the check read
/// a token alike.
pub(crate) proof fn lemma_value_check(t: Seq<u8>, i: int)
    ensures
        value_from(t, i) is Some <==> (first_bad(t, i) is None && lands(t, i)),
    decreases t.len() - i,
{
    if 0 <= i && i + 1 < t.len() {
        if t[i] == 92u8 {
            if simple(t[i + 1]) {
                lemma_value_check(t, i + 2);
            } else if t[i + 1] == 117u8 && digits_ok(t, i) {
                let c = brace(t, i + 3)->Some_0;
                lemma_brace(t, i + 3);
                if is_char_value(hex_value(t.subrange(i + 3, c))) {
                    lemma_value_check(t, c + 1);
                    assert forall|k: int| i + 2 <= k < c + 1 implies t[k] != 92u8 by {
                        if i + 3 <= k < c {
                            assert(is_hex(t[k]));
                        }
                    }
                    lemma_first_bad_skip(t, i + 2, c + 1);
                }
            }
        } else {
            lemma_value_check(t, i + 1);
        }
    }
}

/// `after` twice is `after` once with both prefixes.
proof fn lemma_after_after(a: Seq<u8>, b: Seq<u8>, o: Option<Seq<u8>>)
    ensures
        after(a, after(b, o)) == after(a + b, o),
{
    if let Some(s) = o {
        assert(a + (b + s) =~= (a + b) + s);
    }
}

/// Whether `t` is a `"…"` token: two bytes at least, a `"` at each end.
pub(crate) open spec fn quoted(t: Seq<u8>) -> bool {
    t.len() >= 2 && t[0] == 34u8 && t[t.len() - 1] == 34u8
}

/// The escapes of a `"…"` EQL string that a backslash and one character
/// write, as a table of the shared kernel (`opentide_core::escape`): a
/// backspace, a form feed, a line feed, a carriage return, a tab, `"`, `'`
/// and `\`. `\u{h}` is EQL's own, outside the table.
pub(crate) open spec fn eql_named() -> Seq<(char, char)> {
    seq![
        ('\u{8}', 'b'),
        ('\u{c}', 'f'),
        ('\n', 'n'),
        ('\r', 'r'),
        ('\t', 't'),
        ('"', '"'),
        ('\'', '\''),
        ('\\', '\\'),
    ]
}

/// EQL's lexer agrees with the table's decoder on every code: the code `k`
/// and the character it names are ASCII, `\` escapes `k` alone (`simple`),
/// and the byte it stands for (`named`) is that character's.
proof fn lemma_eql_named_agrees(k: char)
    ensures
        opentide_core::escape::named_by(eql_named(), k) matches Some(c) ==> (k as u32) < 0x80
            && (c as u32) < 0x80 && simple((k as u32) as u8) && named((k as u32) as u8) == (c as u32)
            as u8,
{
    let n = eql_named();
    opentide_core::escape::lemma_named_by_index_of(n, k);
    if opentide_core::escape::named_by(n, k) is Some {
        let i = choose|i: int|
            0 <= i < n.len() && (#[trigger] n[i]).1 == k && n[i].0
                == opentide_core::escape::named_by(n, k)->Some_0;
        if i == 0 {
            assert(n[0] == ('\u{8}', 'b'));
        } else if i == 1 {
            assert(n[1] == ('\u{c}', 'f'));
        } else if i == 2 {
            assert(n[2] == ('\n', 'n'));
        } else if i == 3 {
            assert(n[3] == ('\r', 'r'));
        } else if i == 4 {
            assert(n[4] == ('\t', 't'));
        } else if i == 5 {
            assert(n[5] == ('"', '"'));
        } else if i == 6 {
            assert(n[6] == ('\'', '\''));
        } else {
            assert(n[7] == ('\\', '\\'));
        }
    }
}

/// `after` of nothing is the bytes as they are.
proof fn lemma_after_empty(o: Option<Seq<u8>>)
    ensures
        after(Seq::empty(), o) == o,
{
    if let Some(s) = o {
        assert(Seq::<u8>::empty() + s =~= s);
    }
}

/// Bytes from `a` to `b` with no `\` among them, before the last byte, are
/// themselves in the value.
proof fn lemma_value_plain(t: Seq<u8>, a: int, b: int)
    requires
        0 <= a <= b < t.len(),
        forall|k: int| a <= k < b ==> t[k] != 92u8,
    ensures
        value_from(t, a) == after(t.subrange(a, b), value_from(t, b)),
    decreases b - a,
{
    if a == b {
        assert(t.subrange(a, b) =~= Seq::<u8>::empty());
        lemma_after_empty(value_from(t, b));
    } else {
        lemma_value_plain(t, a + 1, b);
        lemma_after_after(seq![t[a]], t.subrange(a + 1, b), value_from(t, b));
        assert(seq![t[a]] + t.subrange(a + 1, b) =~= t.subrange(a, b));
    }
}

/// The UTF-8 bytes of a character that is no `\` hold no `\`.
proof fn lemma_no_backslash_byte(c: char)
    requires
        c != '\\',
    ensures
        forall|k: int|
            0 <= k < vstd::utf8::encode_scalar(c as u32).len() ==> #[trigger] vstd::utf8::encode_scalar(
                c as u32,
            )[k] != 92u8,
{
    opentide_spec::lemma_encode_scalar(c);
    let e = vstd::utf8::encode_scalar(c as u32);
    assert forall|k: int| 0 <= k < e.len() implies #[trigger] e[k] != 92u8 by {
        if k >= 1 {
            assert(vstd::utf8::is_continuation_byte(e[k]));
        } else if (c as u32) >= 0x80 {
            assert(e[0] >= 0x80u8);
        }
    }
}

/// The table's decoder agrees with the EQL lexer's: a body `b` with nothing
/// bare under EQL's table, read by `escape::read` as `v`, is `v`'s bytes in
/// the value of any token that holds `b`'s bytes from byte `i`, before its
/// last byte, whatever follows. The agreement a language proves for its
/// table (`opentide_core::escape`, as `lemma_kql_read_agrees`), by
/// `lemma_eql_named_agrees` for each escape.
pub(crate) proof fn lemma_eql_read_agrees(
    t: opentide_core::escape::Escapes,
    b: Seq<char>,
    v: Seq<char>,
    tok: Seq<u8>,
    i: int,
)
    requires
        t.escape == '\\',
        t.named@ == eql_named(),
        opentide_core::escape::no_bare(t, b),
        opentide_core::escape::read(t, b) == Some(v),
        0 <= i,
        i + vstd::utf8::encode_utf8(b).len() < tok.len(),
        tok.subrange(i, i + vstd::utf8::encode_utf8(b).len()) == vstd::utf8::encode_utf8(b),
    ensures
        value_from(tok, i) == after(
            vstd::utf8::encode_utf8(v),
            value_from(tok, i + vstd::utf8::encode_utf8(b).len()),
        ),
    decreases b.len(),
{
    let e = vstd::utf8::encode_utf8(b);
    if b.len() == 0 {
        assert(v =~= Seq::<char>::empty());
        lemma_after_empty(value_from(tok, i));
    } else if b[0] == '\\' {
        let k = b[1];
        let c = opentide_core::escape::named_by(t.named@, k)->Some_0;
        let rest = b.skip(2);
        let w = opentide_core::escape::read(t, rest)->Some_0;
        lemma_eql_named_agrees(k);
        opentide_spec::lemma_encode_scalar('\\');
        opentide_spec::lemma_encode_scalar(k);
        opentide_spec::lemma_encode_scalar(c);
        assert(b =~= seq!['\\', k] + rest);
        vstd::utf8::encode_utf8_concat(seq!['\\', k], rest);
        assert(seq!['\\', k] =~= seq!['\\'].push(k));
        vstd::utf8::encode_utf8_push(seq!['\\'], k);
        assert(seq!['\\'] =~= Seq::<char>::empty().push('\\'));
        vstd::utf8::encode_utf8_push(Seq::<char>::empty(), '\\');
        assert(vstd::utf8::encode_utf8(Seq::<char>::empty()) =~= Seq::<u8>::empty());
        let er = vstd::utf8::encode_utf8(rest);
        assert(e =~= seq![92u8, (k as u32) as u8] + er);
        assert(tok[i] == e[0]);
        assert(tok[i + 1] == e[1]);
        assert(tok.subrange(i + 2, i + 2 + er.len()) =~= er) by {
            assert forall|m: int| 0 <= m < er.len() implies tok.subrange(i + 2, i + 2 + er.len())[m]
                == er[m] by {
                assert(tok[i + 2 + m] == tok.subrange(i, i + e.len())[2 + m]);
            }
        }
        lemma_eql_read_agrees(t, rest, w, tok, i + 2);
        assert(v =~= seq![c] + w);
        assert(v =~= Seq::<char>::empty().push(c) + w);
        vstd::utf8::encode_utf8_concat(seq![c], w);
        assert(seq![c] =~= Seq::<char>::empty().push(c));
        vstd::utf8::encode_utf8_push(Seq::<char>::empty(), c);
        assert(vstd::utf8::encode_scalar(c as u32) =~= seq![(c as u32) as u8]);
        assert(vstd::utf8::encode_utf8(v) =~= seq![named((k as u32) as u8)]
            + vstd::utf8::encode_utf8(w));
        lemma_after_after(
            seq![named((k as u32) as u8)],
            vstd::utf8::encode_utf8(w),
            value_from(tok, i + 2 + er.len()),
        );
    } else {
        let c = b[0];
        let rest = b.skip(1);
        let w = opentide_core::escape::read(t, rest)->Some_0;
        let ec = vstd::utf8::encode_scalar(c as u32);
        let er = vstd::utf8::encode_utf8(rest);
        assert(b =~= seq![c] + rest);
        vstd::utf8::encode_utf8_concat(seq![c], rest);
        assert(seq![c] =~= Seq::<char>::empty().push(c));
        vstd::utf8::encode_utf8_push(Seq::<char>::empty(), c);
        assert(vstd::utf8::encode_utf8(Seq::<char>::empty()) =~= Seq::<u8>::empty());
        assert(e =~= ec + er);
        lemma_no_backslash_byte(c);
        assert forall|m: int| i <= m < i + ec.len() implies tok[m] != 92u8 by {
            assert(tok[m] == tok.subrange(i, i + e.len())[m - i]);
            assert(e[m - i] == ec[m - i]);
        }
        lemma_value_plain(tok, i, i + ec.len());
        assert(tok.subrange(i, i + ec.len()) =~= ec) by {
            assert forall|m: int| 0 <= m < ec.len() implies tok.subrange(i, i + ec.len())[m]
                == ec[m] by {
                assert(tok[i + m] == tok.subrange(i, i + e.len())[m]);
            }
        }
        assert(tok.subrange(i + ec.len(), i + ec.len() + er.len()) =~= er) by {
            assert forall|m: int| 0 <= m < er.len() implies tok.subrange(
                i + ec.len(),
                i + ec.len() + er.len(),
            )[m] == er[m] by {
                assert(tok[i + ec.len() + m] == tok.subrange(i, i + e.len())[ec.len() + m]);
            }
        }
        lemma_eql_read_agrees(t, rest, w, tok, i + ec.len());
        assert(v =~= seq![c] + w);
        vstd::utf8::encode_utf8_concat(seq![c], w);
        lemma_after_after(ec, vstd::utf8::encode_utf8(w), value_from(tok, i + e.len()));
    }
}

} // verus!

/// `x == TRUE` reads a field named `TRUE`: keywords are lower case.
pub(crate) fn check_field_case(node: &ast::Field, source: &str, out: &mut Vec<Diagnostic>) {
    let node = node.syntax();
    let t = text(node, source).trim_start_matches('?').trim();
    let lower = t.to_ascii_lowercase();
    if KEYWORD_WORDS.contains(&lower.as_str()) && t != lower {
        out.push(
            Diagnostic::warning(
                codes::EQL_CASE_SENSITIVE,
                format!("EQL keywords are lower case: `{t}` here is a field name, not `{lower}`"),
                range(source, span(node)),
            )
            .with_suggestion(lower),
        );
    }
}

/// Categories compare case-sensitively with `event.category`, which ECS keeps lower case:
/// `PROCESS where` matches nothing.
pub(crate) fn check_category_case(
    node: &ast::EventCategory,
    source: &str,
    out: &mut Vec<Diagnostic>,
) {
    let node = node.syntax();
    let written = text(node, source);
    let t = written.trim_matches('"');
    if t.chars().any(|c| c.is_ascii_uppercase()) {
        out.push(
            Diagnostic::warning(
                codes::EQL_CASE_SENSITIVE,
                format!(
                    "event category `{t}` is compared case-sensitively; ECS categories are lower case"
                ),
                range(source, span(node)),
            )
            .with_suggestion(written.to_ascii_lowercase()),
        );
    }
}

/// `==` and `!=` do not expand wildcards, so `"*.exe"` is matched literally.
pub(crate) fn check_comparison_wildcard(
    node: &ast::Comparison,
    source: &str,
    out: &mut Vec<Diagnostic>,
) {
    let operator = node.operator().map(|t| t.text().to_owned());
    check_literal_wildcard(operator, node.right().into_iter(), source, out);
}

/// Neither do `in` and `in~`, in the values after a predicate's subject.
pub(crate) fn check_predicate_wildcard(
    node: &ast::PredicateExpression,
    source: &str,
    out: &mut Vec<Diagnostic>,
) {
    let operator = node.operator().map(|t| t.text().to_owned());
    check_literal_wildcard(operator, node.exprs().skip(1), source, out);
}

/// The first string among `candidates` with a `*` matched literally. A `*` next to a
/// backslash (`\\*\\ADMIN$`) is left alone.
fn check_literal_wildcard(
    operator: Option<String>,
    candidates: impl Iterator<Item = ast::Expr>,
    source: &str,
    out: &mut Vec<Diagnostic>,
) {
    let operator = operator.unwrap_or_default();
    if !matches!(operator.as_str(), "==" | "!=" | "in" | "in~") {
        return;
    }
    for value in candidates {
        let ast::Expr::String(value) = value else {
            continue;
        };
        let value = value.syntax();
        let t = text(value, source);
        let bytes = t.as_bytes();
        let wild = bytes.iter().enumerate().any(|(i, b)| {
            *b == b'*'
                && bytes.get(i.wrapping_sub(1)) != Some(&b'\\')
                && bytes.get(i + 1) != Some(&b'\\')
        });
        if wild {
            // `like` under `!=` would drop the negation (#4681).
            let suggestion = match operator.as_str() {
                "!=" => "not … like",
                "==" => "like",
                _ => ":",
            };
            out.push(
                Diagnostic::warning(
                    codes::EQL_LITERAL_WILDCARD,
                    format!(
                        "`{operator}` matches `*` literally; use `{suggestion}` for a wildcard"
                    ),
                    range(source, span(value)),
                )
                .with_suggestion(suggestion),
            );
            return;
        }
    }
}

/// Name, `~`, and arity checks. Returns whether the call resolves, so its argument types are
/// worth checking.
pub(crate) fn check_function(
    call: &ast::FunctionCall,
    source: &str,
    catalog: &Catalog,
    out: &mut Vec<Diagnostic>,
) -> bool {
    let Some(name_node) = call.name() else {
        return false;
    };
    let raw = text(name_node.syntax(), source);
    let (name, insensitive) = match raw.strip_suffix('~') {
        Some(base) => (base, true),
        None => (raw, false),
    };
    let name_span = span(name_node.syntax());
    match catalog.function(name) {
        Some(row) if insensitive && !row.case_insensitive => {
            out.push(Diagnostic::error(
                codes::EQL_UNKNOWN_FUNCTION,
                format!("function `{name}` has no case-insensitive `{name}~` form"),
                range(source, name_span),
            ));
            false
        }
        Some(row) => {
            let args = call.exprs().count();
            let too_many = row.max_args.is_some_and(|m| args > m);
            if args < row.min_args || too_many {
                let expected = match row.max_args {
                    Some(m) if m == row.min_args => format!("{m}"),
                    Some(m) => format!("{} to {m}", row.min_args),
                    None => format!("at least {}", row.min_args),
                };
                out.push(Diagnostic::error(
                    codes::EQL_FUNCTION_ARITY,
                    format!("`{}` takes {expected} arguments, found {args}", row.name),
                    range(source, span(call.syntax())),
                ));
                return false;
            }
            true
        }
        None => {
            let mut d = Diagnostic::error(
                codes::EQL_UNKNOWN_FUNCTION,
                format!("unknown EQL function `{name}`"),
                range(source, name_span),
            );
            if let Some(s) =
                suggest::closest(name, catalog.functions.iter().map(|f| f.name.as_str()))
            {
                // `~` ignores case: a name without it would match less.
                if !insensitive {
                    d = d.with_suggestion(s);
                } else if catalog.function(s).is_some_and(|row| row.case_insensitive) {
                    d = d.with_suggestion(format!("{s}~"));
                }
            }
            out.push(d);
            false
        }
    }
}

#[expect(
    clippy::cast_possible_truncation,
    reason = "check_runs returns 1..=MAX_RUNS (100)"
)]
pub(crate) fn check_sequence(sequence: &ast::Sequence, source: &str, out: &mut Vec<Diagnostic>) {
    // `sequence with maxspan=... by k` is rejected: `by` must come first.
    let params = sequence.params().next();
    if let (Some(p), Some(b)) = (&params, sequence.by().next())
        && p.syntax().text_range().start() < b.syntax().text_range().start()
    {
        out.push(Diagnostic::error(
            codes::EQL_PARSE_ERROR,
            "specify sequence `by` before `with maxspan`, not after",
            range(source, span(b.syntax())),
        ));
    }
    let maxspan = params.and_then(|p| p.maxspan());
    if let Some(unit) = &maxspan {
        check_maxspan(unit, source, out);
    }
    // `LogicalPlanBuilder.visitSequence` expands `runs` over every term, the `until` term
    // included, then takes the last query as `until`.
    let (terms, until) = (sequence.terms(), sequence.until());
    let mut expanded: Vec<bool> = Vec::new();
    for term in &terms {
        let runs = check_runs(term.term_option(), source, out);
        expanded.extend(std::iter::repeat_n(
            is_missing_term(term.subquery()),
            runs as usize,
        ));
    }
    if let Some(until) = &until {
        let runs = check_runs(until.term_option(), source, out);
        expanded.extend(std::iter::repeat_n(
            is_missing_term(until.subquery()),
            runs as usize,
        ));
        check_until(until, runs, source, out);
    }
    let keyword = range(source, first_child_span(sequence.syntax()));
    let queries = expanded.len() as u64;
    if queries < 2 {
        out.push(Diagnostic::error(
            codes::EQL_PARSE_ERROR,
            format!("a sequence requires a minimum of 2 queries, found [{queries}]"),
            keyword,
        ));
    } else if until.is_some() && queries == 2 {
        out.push(Diagnostic::error(
            codes::EQL_PARSE_ERROR,
            "a sequence requires a minimum of 2 queries besides `until`, found [1]",
            keyword,
        ));
    }
    if queries > MAX_SEQUENCE_QUERIES {
        out.push(Diagnostic::error(
            codes::EQL_PARSE_ERROR,
            format!(
                "a sequence cannot contain more than {MAX_SEQUENCE_QUERIES} queries after `runs`, found [{queries}]"
            ),
            keyword,
        ));
    }
    let keys = terms.iter().chain(&until).map(|t| (t.by(), t.syntax()));
    check_key_counts(keys, source, out);
    if until.is_some() {
        expanded.pop();
    }
    let missing = expanded.iter().filter(|m| **m).count();
    if missing > 0 && maxspan.is_none() {
        out.push(Diagnostic::error(
            codes::EQL_PARSE_ERROR,
            "`maxspan` is required for sequences with missing events",
            keyword,
        ));
    }
    if !expanded.is_empty() && missing == expanded.len() {
        out.push(Diagnostic::error(
            codes::EQL_PARSE_ERROR,
            "a sequence requires at least one positive event query",
            keyword,
        ));
    }
    if maxspan.is_none() && missing == 0 {
        out.push(Diagnostic {
            severity: Severity::Hint,
            ..Diagnostic::warning(
                codes::EQL_MAXSPAN_MISSING,
                "sequence has no `with maxspan=`: its events can be any distance apart within the search window. A maxspan bounds matches and the partial sequences Elasticsearch keeps",
                keyword,
            )
        });
    }
}

/// `until [...] with runs=n` repeats the `until` query: only the last copy ends sequences, the
/// other copies become ordinary steps. `until ![...]` parses, but Elasticsearch documents no
/// meaning for it.
fn check_until(until: &ast::SequenceTerm, runs: u64, source: &str, out: &mut Vec<Diagnostic>) {
    if let Some(option) = until.term_option()
        && runs > 1
    {
        out.push(Diagnostic::warning(
            codes::EQL_UNTIL_TERM,
            format!(
                "`runs` on the `until` term adds {} copies of it as ordinary sequence steps before the real `until`; remove `with runs`",
                runs - 1
            ),
            range(source, span(option.syntax())),
        ));
    }
    if let Some(subquery) = until.subquery()
        && opens_missing(&subquery)
    {
        let open = subquery
            .open()
            .map_or_else(|| span(until.syntax()), |open| span(open.syntax()));
        out.push(Diagnostic::warning(
            codes::EQL_UNTIL_TERM,
            "a missing event (`![`) as the `until` term parses, but Elasticsearch documents no behaviour for it; use `[`",
            range(source, open),
        ));
    }
}

/// Number of queries a term contributes (`with runs=n` repeats it).
fn check_runs(option: Option<ast::TermOption>, source: &str, out: &mut Vec<Diagnostic>) -> u64 {
    let Some(option) = option else {
        return 1;
    };
    let key = option.key().map_or("", |k| text(k.syntax(), source));
    let at = range(source, span(option.syntax()));
    if key != "runs" {
        out.push(Diagnostic::error(
            codes::EQL_PARSE_ERROR,
            format!("unrecognized option [{key}], expecting [runs]"),
            at,
        ));
        return 1;
    }
    let value = option.value().map_or("", |v| text(v.syntax(), source));
    // Only an integer literal is read; a decimal leaves `runs` at 1.
    if !value.bytes().all(|b| b.is_ascii_digit()) {
        out.push(Diagnostic::warning(
            codes::EQL_RUNS_IGNORED,
            format!(
                "Elasticsearch ignores a decimal `runs` value: [{value}] runs the query once; use an integer from 1 to {MAX_RUNS}"
            ),
            at,
        ));
        return 1;
    }
    match value.parse::<u64>() {
        Ok(n) if (1..=MAX_RUNS).contains(&n) => n,
        Ok(0) => {
            out.push(Diagnostic::error(
                codes::EQL_PARSE_ERROR,
                "a positive `runs` value is required; found [0]",
                at,
            ));
            1
        }
        // Larger than a long reads as a double, whose long value is still over the limit.
        _ => {
            out.push(Diagnostic::error(
                codes::EQL_PARSE_ERROR,
                format!("a query cannot be repeated more than {MAX_RUNS} times; found [{value}]"),
                at,
            ));
            1
        }
    }
}

/// `maxspan=<value><unit>`.
fn check_maxspan(unit: &ast::TimeUnit, source: &str, out: &mut Vec<Diagnostic>) {
    let value = unit.value().map_or("", |v| text(v.syntax(), source));
    let suffix = unit.unit().map(|u| text(u.syntax(), source));
    let at = range(source, span(unit.syntax()));
    // The proved reader (`opentide_core::duration`, #2607): what
    // `maxspan_millis` accepts is exactly what reports nothing here.
    match opentide_core::duration::decimal_u64(value) {
        Some(0) => out.push(Diagnostic::error(
            codes::EQL_MAXSPAN_UNIT,
            "a positive `maxspan` value is required; found [0]",
            at,
        )),
        Some(_) => {}
        None => out.push(Diagnostic::error(
            codes::EQL_MAXSPAN_UNIT,
            format!("decimal time interval [{value}] is not supported; use a positive integer"),
            at,
        )),
    }
    match suffix {
        None => out.push(
            Diagnostic::error(
                codes::EQL_MAXSPAN_UNIT,
                format!("no time unit in `maxspan={value}`; use one of ms, s, m, h, d"),
                at,
            )
            .with_suggestion(format!("{value}s")),
        ),
        Some(u) if opentide_core::duration::maxspan_factor(u).is_none() => {
            out.push(Diagnostic::error(
                codes::EQL_MAXSPAN_UNIT,
                format!("unrecognized time unit [{u}] in `maxspan`; use one of ms, s, m, h, d"),
                at,
            ));
        }
        Some(_) => {}
    }
}

pub(crate) fn check_sample(sample: &ast::Sample, source: &str, out: &mut Vec<Diagnostic>) {
    let terms: Vec<ast::JoinTerm> = sample.join_terms().collect();
    let keyword = range(source, first_child_span(sample.syntax()));
    if terms.len() < 2 {
        out.push(Diagnostic::error(
            codes::EQL_PARSE_ERROR,
            format!(
                "a sample requires a minimum of 2 queries, found [{}]",
                terms.len()
            ),
            keyword,
        ));
    }
    if let Some(over) = terms.get(MAX_SAMPLE_QUERIES) {
        out.push(Diagnostic::error(
            codes::EQL_PARSE_ERROR,
            format!(
                "a sample cannot contain more than {MAX_SAMPLE_QUERIES} queries, found [{}]",
                terms.len()
            ),
            range(source, span(over.syntax())),
        ));
    }
    check_key_counts(terms.iter().map(|t| (t.by(), t.syntax())), source, out);
    if sample.by().is_none() && terms.iter().any(|t| t.by().is_none()) {
        out.push(Diagnostic::error(
            codes::EQL_PARSE_ERROR,
            "a sample must have at least one join key, found none",
            keyword,
        ));
    }
}

/// Every term of a sequence or sample (and `until`) names the same number of join keys: each
/// term's `by`, with the term itself for a finding where it has none.
fn check_key_counts<'a>(
    terms: impl Iterator<Item = (Option<ast::JoinKeys>, &'a SyntaxNode)>,
    source: &str,
    out: &mut Vec<Diagnostic>,
) {
    let mut expected: Option<usize> = None;
    for (by, term) in terms {
        let keys = by.as_ref().map_or(0, |b| b.exprs().count());
        match expected {
            None => expected = Some(keys),
            Some(e) if e != keys => {
                let at = by.map_or_else(|| span(term), |b| span(b.syntax()));
                out.push(Diagnostic::error(
                    codes::EQL_PARSE_ERROR,
                    format!("inconsistent number of join keys specified; expected [{e}] but found [{keys}]"),
                    range(source, at),
                ));
                return;
            }
            _ => {}
        }
    }
}

/// `| head n` and `| tail n` only, with one non-negative integer; a sample takes no pipe.
pub(crate) fn check_pipes(
    root: &ast::SourceFile,
    source: &str,
    catalog: &Catalog,
    out: &mut Vec<Diagnostic>,
) {
    let is_sample = matches!(root.query(), Some(ast::Query::Sample(_)));
    for pipe in root.pipe_stages() {
        let Some(name_node) = pipe.name() else {
            continue;
        };
        let name = text(name_node.syntax(), source);
        if is_sample {
            out.push(Diagnostic::error(
                codes::EQL_UNSUPPORTED,
                "samples do not support pipes",
                range(source, span(pipe.syntax())),
            ));
            continue;
        }
        if catalog.pipe(name).is_none() {
            let endgame = matches!(
                name,
                "count" | "filter" | "sort" | "unique" | "unique_count"
            );
            let message = if endgame {
                format!(
                    "Elasticsearch EQL does not support the `{name}` pipe; only `head` and `tail`"
                )
            } else {
                format!("unrecognized pipe [{name}]; Elasticsearch EQL supports `head` and `tail`")
            };
            out.push(unsupported(source, &message, span(name_node.syntax())));
            continue;
        }
        let args: Vec<ast::Expr> = pipe.exprs().collect();
        // A Java `int`: Elasticsearch rejects `head 2147483648`.
        let positive_int = matches!(args.as_slice(), [ast::Expr::Number(n)]
            if text(n.syntax(), source).parse::<i32>().is_ok_and(|n| n >= 0));
        if !positive_int {
            out.push(Diagnostic::error(
                codes::EQL_PARSE_ERROR,
                format!("pipe [{name}] expects exactly one positive integer argument"),
                range(source, span(pipe.syntax())),
            ));
        }
    }
}

pub(crate) fn unsupported(source: &str, message: &str, at: ByteSpan) -> Diagnostic {
    Diagnostic::error(codes::EQL_UNSUPPORTED, message, range(source, at))
}

/// `join`, lineage, an index, and a missing event outside a sequence: Elasticsearch rejects
/// each.
pub(crate) fn check_shape(node: &SyntaxNode, source: &str, out: &mut Vec<Diagnostic>) {
    if ast::Index::can_cast(node.kind()) {
        out.push(Diagnostic::error(
            codes::EQL_UNSUPPORTED,
            "array indexes are not supported in Elasticsearch EQL",
            range(source, span(node)),
        ));
    } else if ast::Join::can_cast(node.kind()) {
        out.push(unsupported(
            source,
            "Elasticsearch EQL does not support `join`; use `sequence` or `sample`",
            first_child_span(node),
        ));
    } else if let Some(lineage) = ast::Relationship::cast(node.clone()) {
        let relation = lineage
            .relation()
            .map_or("of", |n| text(n.syntax(), source));
        out.push(unsupported(
            source,
            &format!("Elasticsearch EQL does not support the lineage keyword `{relation} of`"),
            span(node),
        ));
    } else if let Some(subquery) = ast::Subquery::cast(node.clone()) {
        let in_sequence = node
            .parent()
            .and_then(|p| p.parent())
            .is_some_and(|g| ast::Sequence::can_cast(g.kind()));
        if opens_missing(&subquery) && !in_sequence {
            out.push(Diagnostic::error(
                codes::EQL_PARSE_ERROR,
                "missing events (`![ ... ]`) are supported only in sequences",
                range(source, span(node)),
            ));
        }
    }
}
