//! A KQL string literal written from any text: [`kql_string`], the one
//! writer for every caller (the tenant `let` compile of opentide-compile, the
//! exclusions' `let` statements here, #2799), on KQL's escape table
//! ([`kql_escapes`], `opentide_core::escape`, #2920).
//!
//! Proved with Verus (`cargo xtask verify`): the literal is `"`, the text
//! escaped by the table, `"`; read as KQL reads a literal (`kql_read`) it
//! gives the text back and ends at its last character; it holds no line
//! break. `kql_read` is a specification of the lexer's reading, held to the
//! lexer by `tests/kql_string.rs` (`docs/internal/proofs.md`, the trusted
//! base).
//!
//! The analysis's reading of a plain string's body, `kql_body_value`, is on
//! the same table (#2927): proved to be `escape::read` on a body with
//! nothing bare, so it reads `kql_string`'s literal back as its text.

use opentide_core::escape::{self, Escapes};
#[cfg(verus_keep_ghost)]
use opentide_core::escape::{code_of, escaped, named_by, no_bare, read, well_formed, written};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// The entries of [`kql_escapes`].
#[verus_verify]
const KQL_NAMED: [(char, char); 5] = [
    ('\\', '\\'),
    ('"', '"'),
    ('\n', 'n'),
    ('\r', 'r'),
    ('\t', 't'),
];

/// KQL's escape table for a double-quoted string literal: a backslash, then
/// `\`, `"`, `n`, `r` or `t`.
///
/// Proved: the table is `kql_named` after `\`, and well formed.
#[verus_spec(t => ensures t.escape == '\\', t.named@ == kql_named(), well_formed(t))]
pub fn kql_escapes() -> Escapes {
    let t = Escapes {
        escape: '\\',
        named: &KQL_NAMED,
    };
    proof! {
        assert(t.named@ =~= kql_named());
        reveal_with_fuel(code_of, 2);
    }
    t
}

/// `value` as a double-quoted KQL string literal: `"`, `value` escaped by
/// [`kql_escapes`] (`\\`, `\"`, `\n`, `\r` and `\t` for the characters that
/// need them), `"`.
///
/// Proved: read as KQL reads a literal it gives `value` back and ends at its
/// last character, and it holds no line break, so the lexer reads one string
/// token (#2799, #2920).
#[verus_spec(r =>
    ensures
        r@ == seq!['"'] + kql_body(value@) + seq!['"'],
        kql_read(r@.skip(1)) == Some((value@, (r@.len() - 1) as nat)),
        forall|i: int| 0 <= i < r@.len() ==> r@[i] != '\n' && r@[i] != '\r',
)]
pub fn kql_string(value: &str) -> String {
    let t = kql_escapes();
    let mut out = String::with_capacity(value.len().saturating_add(2));
    out.push('"');
    escape::write_into(&t, value, &mut out);
    out.push('"');
    proof! {
        // The kernel's theorems (`write_into`), carried to KQL's reader by
        // the agreement lemma: the round trip is the table's, not re-proved.
        let body = written(t, value@);
        lemma_kql_written(t, value@);
        assert(out@ =~= seq!['"'] + body + seq!['"']);
        lemma_kql_read_agrees(t, body, value@, Seq::empty());
        assert((body + seq!['"'] + Seq::<char>::empty()) =~= out@.skip(1));
        lemma_kql_no_bare_one_line(t, body);
        assert forall|j: int| 0 <= j < out@.len() implies out@[j] != '\n' && out@[j] != '\r' by {
            if j > 0 && j < out@.len() - 1 {
                assert(out@[j] == body[j - 1]);
            }
        }
    }
    out
}

/// The character a backslash before `b` stands for, when it is not `b`
/// itself: a line feed, a tab or a carriage return.
#[verus_spec(r =>
    ensures
        r matches Some(c) ==> b < 0x80u8 && (c as u32) < 0x80 && c as u32 == kql_lenient(b) as u32,
        r is None ==> kql_lenient(b) == b,
)]
fn control_char(b: u8) -> Option<char> {
    match b {
        b'n' => Some('\n'),
        b't' => Some('\t'),
        b'r' => Some('\r'),
        _ => None,
    }
}

/// `raw`'s bytes (`bytes`) from `from` to `to`, for a `from` on a char
/// boundary and a `to` that is the end or an ASCII byte: `str::split_at`, at
/// char boundaries.
#[verus_spec(r =>
    requires
        bytes@ == raw.spec_bytes(),
        from <= to <= raw.spec_bytes().len(),
        vstd::utf8::is_char_boundary(raw.spec_bytes(), from as int),
        to < raw.spec_bytes().len() ==> raw.spec_bytes()[to as int] < 0x80u8,
    ensures
        r.spec_bytes() == raw.spec_bytes().subrange(from as int, to as int),
)]
fn plain_run<'a>(raw: &'a str, bytes: &[u8], from: usize, to: usize) -> &'a str {
    proof! {
        vstd::utf8::encode_utf8_valid_utf8(raw@);
        vstd::utf8::valid_utf8_split(raw.spec_bytes(), from as int);
    }
    let tail = raw.split_at(from).1;
    if to == bytes.len() {
        proof! {
            assert(tail.spec_bytes() =~= raw.spec_bytes().subrange(from as int, to as int));
        }
        return tail;
    }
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

/// The value of a plain (not verbatim) KQL string literal's body `inner`
/// (the text between its quotes), its backslash escapes read as the
/// analysis reads them: `\n`, `\t`, `\r` are control characters, a
/// backslash before any other character is that character, and a backslash
/// at the end is itself.
///
/// Proved (#2927): no panic, and the value's bytes are `kql_value_from` of
/// the body's; on a body with nothing bare under KQL's table it is the
/// table's own reading (`lemma_kql_value_agrees`), so it reads
/// `kql_string`'s literal back as its text (`lemma_kql_value_written`).
/// Text between escapes is copied as the body's own bytes, one `push_str`
/// per run.
#[verus_spec(r => ensures vstd::utf8::encode_utf8(r@) == kql_value_from(inner.spec_bytes(), 0))]
pub(crate) fn kql_body_value(inner: &str) -> String {
    let t = inner.as_bytes();
    let len = t.len();
    proof! {
        vstd::utf8::encode_utf8_valid_utf8(inner@);
        assert(vstd::utf8::encode_utf8(Seq::<char>::empty()) =~= Seq::<u8>::empty());
        assert(t@.subrange(0, 0) =~= Seq::<u8>::empty());
        assert(vstd::utf8::is_char_boundary(t@, 0));
    }
    let mut out = String::with_capacity(len);
    let mut i: usize = 0;
    let mut run: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t@ == inner.spec_bytes(),
            len == t@.len(),
            vstd::utf8::valid_utf8(t@),
            run <= i <= len,
            vstd::utf8::is_char_boundary(t@, run as int),
            kql_value_from(t@, 0) == vstd::utf8::encode_utf8(out@) + t@.subrange(
                run as int,
                i as int,
            ) + kql_value_from(t@, i as int),
        decreases len - i,
    ))]
    while i < len {
        if t[i] == b'\\' && i + 1 < len {
            proof_decl! { let ghost before = out@; }
            let plain = plain_run(inner, t, run, i);
            out.push_str(plain);
            proof! {
                vstd::utf8::encode_utf8_concat(before, plain@);
                assert(out@ == before + plain@);
                assert(plain.spec_bytes() == t@.subrange(run as int, i as int));
                opentide_spec::lemma_ascii_char(t@, i as int);
            }
            proof_decl! { let ghost flushed = out@; }
            let next = t[i + 1];
            match control_char(next) {
                Some(c) => {
                    out.push(c);
                    proof! {
                        vstd::utf8::encode_utf8_push(flushed, c);
                        opentide_spec::lemma_encode_scalar(c);
                        assert(vstd::utf8::encode_scalar(c as u32) =~= seq![kql_lenient(next)]);
                        opentide_spec::lemma_ascii_char(t@, i + 1);
                        assert(t@.subrange(i + 2, i + 2) =~= Seq::<u8>::empty());
                        assert(kql_value_from(t@, 0) =~= vstd::utf8::encode_utf8(out@)
                            + t@.subrange(i + 2, i + 2) + kql_value_from(t@, i + 2));
                    }
                    run = i + 2;
                }
                None => {
                    // The byte after the backslash is itself: it starts the
                    // next run, and the scan goes on after it.
                    proof! {
                        assert(t@.subrange(i + 1, i + 2) =~= seq![next]);
                        assert(kql_value_from(t@, 0) =~= vstd::utf8::encode_utf8(out@)
                            + t@.subrange(i + 1, i + 2) + kql_value_from(t@, i + 2));
                    }
                    run = i + 1;
                }
            }
            i += 2;
        } else {
            proof! {
                assert(vstd::utf8::encode_utf8(out@) + t@.subrange(run as int, i + 1)
                    =~= vstd::utf8::encode_utf8(out@) + t@.subrange(run as int, i as int)
                    + seq![t@[i as int]]);
                assert(kql_value_from(t@, 0) =~= vstd::utf8::encode_utf8(out@) + t@.subrange(
                    run as int,
                    i + 1,
                ) + kql_value_from(t@, i + 1));
            }
            i += 1;
        }
    }
    proof_decl! { let ghost before = out@; }
    let plain = plain_run(inner, t, run, len);
    out.push_str(plain);
    proof! {
        vstd::utf8::encode_utf8_concat(before, plain@);
        assert(out@ == before + plain@);
        assert(plain.spec_bytes() == t@.subrange(run as int, len as int));
        assert(kql_value_from(t@, len as int) =~= Seq::<u8>::empty());
        assert(vstd::utf8::encode_utf8(out@) =~= vstd::utf8::encode_utf8(before) + t@.subrange(
            run as int,
            len as int,
        ) + Seq::<u8>::empty());
    }
    out
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// What KQL reads for the escape `\c`: the character the writer escapes
/// with it, `None` for any other letter.
pub open spec fn kql_unescape(c: char) -> Option<char> {
    if c == '\\' {
        Some('\\')
    } else if c == '"' {
        Some('"')
    } else if c == 'n' {
        Some('\n')
    } else if c == 'r' {
        Some('\r')
    } else if c == 't' {
        Some('\t')
    } else {
        None
    }
}

/// How a string literal's body is read, as KQL reads it, from the text after
/// the opening quote: the value up to the first quote that is not escaped,
/// and how many characters that took, the closing quote included. `None`
/// when no quote ends it or an escape is not one of the five.
pub open spec fn kql_read(text: Seq<char>) -> Option<(Seq<char>, nat)>
    decreases text.len(),
{
    if text.len() == 0 {
        None
    } else if text[0] == '"' {
        Some((Seq::empty(), 1))
    } else if text[0] == '\\' {
        if text.len() < 2 {
            None
        } else {
            match (kql_unescape(text[1]), kql_read(text.skip(2))) {
                (Some(c), Some((rest, used))) => Some((seq![c] + rest, used + 2)),
                _ => None,
            }
        }
    } else {
        match kql_read(text.skip(1)) {
            Some((rest, used)) => Some((seq![text[0]] + rest, used + 1)),
            None => None,
        }
    }
}

/// KQL's named escapes: `\\`, `\"`, `\n`, `\r`, `\t`.
pub open spec fn kql_named() -> Seq<(char, char)> {
    seq![('\\', '\\'), ('"', '"'), ('\n', 'n'), ('\r', 'r'), ('\t', 't')]
}

/// The characters the writer puts for `c`: a backslash and its code in
/// `kql_named` (`\\`, `\"`, `\n`, `\r`, `\t`), or `c` itself. Stated over the
/// table's entries, so the five pairs are written once in spec (and once in
/// the `KQL_NAMED` the code reads); `kql_unescape`, the reader, stays apart.
pub open spec fn kql_escape(c: char) -> Seq<char> {
    match code_of(kql_named(), c) {
        Some(k) => seq!['\\', k],
        None => seq![c],
    }
}

/// The body of the literal of `value`: each character escaped.
pub open spec fn kql_body(value: Seq<char>) -> Seq<char>
    decreases value.len(),
{
    if value.len() == 0 {
        Seq::empty()
    } else {
        kql_escape(value[0]) + kql_body(value.skip(1))
    }
}

/// The table writes each character as KQL's own escape does: `\\` and the
/// letter for one of the five, the character itself for any other.
proof fn lemma_kql_escaped(t: Escapes, c: char)
    requires
        t.escape == '\\',
        t.named@ == kql_named(),
    ensures
        escaped(t, c) == kql_escape(c),
{
}

/// What the table writes for `value` is KQL's body of it.
proof fn lemma_kql_written(t: Escapes, value: Seq<char>)
    requires
        t.escape == '\\',
        t.named@ == kql_named(),
    ensures
        written(t, value) == kql_body(value),
    decreases value.len(),
{
    reveal_with_fuel(written, 2);
    reveal_with_fuel(kql_body, 2);
    if value.len() > 0 {
        lemma_kql_escaped(t, value[0]);
        lemma_kql_written(t, value.skip(1));
    }
}

/// The code `k` names in KQL's table is what KQL reads for `\\k`: the
/// table and the reader agree, escape for escape.
proof fn lemma_kql_named_by(k: char)
    ensures
        named_by(kql_named(), k) == kql_unescape(k),
{
    reveal_with_fuel(named_by, 6);
    let n = kql_named();
    assert(n.skip(1) =~= seq![('"', '"'), ('\n', 'n'), ('\r', 'r'), ('\t', 't')]);
    assert(n.skip(1).skip(1) =~= seq![('\n', 'n'), ('\r', 'r'), ('\t', 't')]);
    assert(n.skip(1).skip(1).skip(1) =~= seq![('\r', 'r'), ('\t', 't')]);
    assert(n.skip(1).skip(1).skip(1).skip(1) =~= seq![('\t', 't')]);
    assert(n.skip(1).skip(1).skip(1).skip(1).skip(1) =~= Seq::<(char, char)>::empty());
}

/// KQL's reader agrees with the table's canonical decoder (`escape::read`)
/// on text with nothing bare: a body `b` the table reads as `v`, then a
/// closing quote, is read by KQL as `v`, ending at that quote. This is the
/// obligation a language takes on when it brings a table
/// (`opentide_core::escape`); with `escape::lemma_read_written` it gives
/// `kql_string`'s round trip.
pub proof fn lemma_kql_read_agrees(t: Escapes, b: Seq<char>, v: Seq<char>, rest: Seq<char>)
    requires
        t.escape == '\\',
        t.named@ == kql_named(),
        no_bare(t, b),
        read(t, b) == Some(v),
    ensures
        kql_read(b + seq!['"'] + rest) == Some((v, b.len() + 1)),
    decreases b.len(),
{
    reveal_with_fuel(kql_read, 2);
    let text = b + seq!['"'] + rest;
    if b.len() == 0 {
        assert(text =~= seq!['"'] + rest);
        assert(text[0] == '"');
        assert(v =~= Seq::<char>::empty());
    } else if b[0] == '\\' {
        lemma_kql_named_by(b[1]);
        let c = named_by(t.named@, b[1])->Some_0;
        let tail = read(t, b.skip(2))->Some_0;
        lemma_kql_read_agrees(t, b.skip(2), tail, rest);
        assert(text[0] == '\\');
        assert(text[1] == b[1]);
        assert(text.skip(2) =~= b.skip(2) + seq!['"'] + rest);
        assert(v =~= seq![c] + tail);
    } else {
        // Not escaped by the table, so neither a quote nor a backslash.
        reveal_with_fuel(code_of, 6);
        let tail = read(t, b.skip(1))->Some_0;
        lemma_kql_read_agrees(t, b.skip(1), tail, rest);
        assert(text[0] == b[0]);
        assert(text.skip(1) =~= b.skip(1) + seq!['"'] + rest);
        assert(v =~= seq![b[0]] + tail);
    }
}

/// Text with nothing bare under KQL's table holds no line break: a bare one
/// would be escaped, and no code is one.
proof fn lemma_kql_no_bare_one_line(t: Escapes, b: Seq<char>)
    requires
        t.escape == '\\',
        t.named@ == kql_named(),
        no_bare(t, b),
    ensures
        forall|i: int| 0 <= i < b.len() ==> b[i] != '\n' && b[i] != '\r',
    decreases b.len(),
{
    reveal_with_fuel(code_of, 6);
    if b.len() > 0 {
        let step: int = if b[0] == '\\' {
            2
        } else {
            1
        };
        if b[0] == '\\' {
            lemma_kql_named_by(b[1]);
        }
        lemma_kql_no_bare_one_line(t, b.skip(step));
        assert forall|i: int| 0 <= i < b.len() implies b[i] != '\n' && b[i] != '\r' by {
            if i >= step {
                assert(b[i] == b.skip(step)[i - step]);
            }
        }
    }
}

/// The byte a backslash before `b` stands for in a plain KQL string's value,
/// as the analysis reads it: `n`, `t` and `r` are a line feed, a tab and a
/// carriage return, and any other byte is itself (`\\`, `\"`, `\'`, and the
/// lenient `\q`, which the lexer takes and the analysis reads as `q`).
pub open spec fn kql_lenient(b: u8) -> u8 {
    if b == 110u8 {
        10u8
    } else if b == 116u8 {
        9u8
    } else if b == 114u8 {
        13u8
    } else {
        b
    }
}

/// The UTF-8 bytes of the value of a plain (not verbatim) string literal's
/// body `t`, read from byte `i`: a backslash and the byte after it are that
/// byte's `kql_lenient`, a backslash at the end is itself, and any other
/// byte is itself. A backslash before a character of several bytes keeps
/// the character: its lead byte is itself, and its other bytes are no
/// backslash.
pub open spec fn kql_value_from(t: Seq<u8>, i: int) -> Seq<u8>
    decreases t.len() - i,
{
    if i < 0 || i >= t.len() {
        Seq::empty()
    } else if t[i] == 92u8 && i + 1 < t.len() {
        seq![kql_lenient(t[i + 1])] + kql_value_from(t, i + 2)
    } else {
        seq![t[i]] + kql_value_from(t, i + 1)
    }
}

/// Bytes from `a` to `b` with no backslash among them are themselves in the
/// value.
proof fn lemma_kql_value_plain(t: Seq<u8>, a: int, b: int)
    requires
        0 <= a <= b <= t.len(),
        forall|k: int| a <= k < b ==> t[k] != 92u8,
    ensures
        kql_value_from(t, a) == t.subrange(a, b) + kql_value_from(t, b),
    decreases b - a,
{
    if a == b {
        assert(t.subrange(a, b) =~= Seq::<u8>::empty());
        assert(Seq::<u8>::empty() + kql_value_from(t, b) =~= kql_value_from(t, b));
    } else {
        lemma_kql_value_plain(t, a + 1, b);
        assert(seq![t[a]] + (t.subrange(a + 1, b) + kql_value_from(t, b)) =~= t.subrange(a, b)
            + kql_value_from(t, b));
    }
}

/// The UTF-8 bytes of a character that is no backslash hold no backslash.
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

/// The code `k` names in KQL's table is ASCII, and what the analysis reads
/// for a backslash before it (`kql_lenient`) is the byte of the character
/// it names.
proof fn lemma_kql_named_lenient(k: char)
    ensures
        named_by(kql_named(), k) matches Some(c) ==> (k as u32) < 0x80 && (c as u32) < 0x80
            && kql_lenient((k as u32) as u8) == (c as u32) as u8,
{
    lemma_kql_named_by(k);
}

/// The analysis's lenient reading agrees with the table's canonical decoder
/// (`escape::read`): a body `b` with nothing bare under KQL's table, read by
/// `escape::read` as `v`, is `v`'s bytes in the value of any body that holds
/// `b`'s bytes from byte `i`, whatever follows. The agreement a language
/// proves for its table (`opentide_core::escape`), as `lemma_kql_read_agrees`
/// does for the lexer's reading.
pub proof fn lemma_kql_value_agrees(t: Escapes, b: Seq<char>, v: Seq<char>, body: Seq<u8>, i: int)
    requires
        t.escape == '\\',
        t.named@ == kql_named(),
        no_bare(t, b),
        read(t, b) == Some(v),
        0 <= i,
        i + vstd::utf8::encode_utf8(b).len() <= body.len(),
        body.subrange(i, i + vstd::utf8::encode_utf8(b).len()) == vstd::utf8::encode_utf8(b),
    ensures
        kql_value_from(body, i) == vstd::utf8::encode_utf8(v) + kql_value_from(
            body,
            i + vstd::utf8::encode_utf8(b).len(),
        ),
    decreases b.len(),
{
    let e = vstd::utf8::encode_utf8(b);
    if b.len() == 0 {
        assert(v =~= Seq::<char>::empty());
        assert(vstd::utf8::encode_utf8(Seq::<char>::empty()) =~= Seq::<u8>::empty());
        assert(Seq::<u8>::empty() + kql_value_from(body, i) =~= kql_value_from(body, i));
    } else if b[0] == '\\' {
        let k = b[1];
        let c = named_by(t.named@, k)->Some_0;
        let rest = b.skip(2);
        let w = read(t, rest)->Some_0;
        lemma_kql_named_lenient(k);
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
        assert(body[i] == e[0]);
        assert(body[i + 1] == e[1]);
        assert(body.subrange(i + 2, i + 2 + er.len()) =~= er) by {
            assert forall|m: int| 0 <= m < er.len() implies body.subrange(
                i + 2,
                i + 2 + er.len(),
            )[m] == er[m] by {
                assert(body[i + 2 + m] == body.subrange(i, i + e.len())[2 + m]);
            }
        }
        lemma_kql_value_agrees(t, rest, w, body, i + 2);
        assert(v =~= seq![c] + w);
        vstd::utf8::encode_utf8_concat(seq![c], w);
        assert(seq![c] =~= Seq::<char>::empty().push(c));
        vstd::utf8::encode_utf8_push(Seq::<char>::empty(), c);
        assert(vstd::utf8::encode_scalar(c as u32) =~= seq![(c as u32) as u8]);
        assert(kql_value_from(body, i) =~= vstd::utf8::encode_utf8(v) + kql_value_from(
            body,
            i + e.len(),
        ));
    } else {
        let c = b[0];
        let rest = b.skip(1);
        let w = read(t, rest)->Some_0;
        let ec = vstd::utf8::encode_scalar(c as u32);
        let er = vstd::utf8::encode_utf8(rest);
        assert(b =~= seq![c] + rest);
        vstd::utf8::encode_utf8_concat(seq![c], rest);
        assert(seq![c] =~= Seq::<char>::empty().push(c));
        vstd::utf8::encode_utf8_push(Seq::<char>::empty(), c);
        assert(vstd::utf8::encode_utf8(Seq::<char>::empty()) =~= Seq::<u8>::empty());
        assert(e =~= ec + er);
        lemma_no_backslash_byte(c);
        assert forall|m: int| i <= m < i + ec.len() implies body[m] != 92u8 by {
            assert(body[m] == body.subrange(i, i + e.len())[m - i]);
            assert(e[m - i] == ec[m - i]);
        }
        lemma_kql_value_plain(body, i, i + ec.len());
        assert(body.subrange(i, i + ec.len()) =~= ec) by {
            assert forall|m: int| 0 <= m < ec.len() implies body.subrange(i, i + ec.len())[m]
                == ec[m] by {
                assert(body[i + m] == body.subrange(i, i + e.len())[m]);
            }
        }
        assert(body.subrange(i + ec.len(), i + ec.len() + er.len()) =~= er) by {
            assert forall|m: int| 0 <= m < er.len() implies body.subrange(
                i + ec.len(),
                i + ec.len() + er.len(),
            )[m] == er[m] by {
                assert(body[i + ec.len() + m] == body.subrange(i, i + e.len())[ec.len() + m]);
            }
        }
        lemma_kql_value_agrees(t, rest, w, body, i + ec.len());
        assert(v =~= seq![c] + w);
        vstd::utf8::encode_utf8_concat(seq![c], w);
        assert(kql_value_from(body, i) =~= vstd::utf8::encode_utf8(v) + kql_value_from(
            body,
            i + e.len(),
        ));
    }
}

/// The analysis reads the body `kql_string` writes for `value` back as
/// `value`: the table's round trip (`escape::lemma_read_written`), carried
/// to the analysis's reading by `lemma_kql_value_agrees`. The writer and
/// the decoder cannot drift apart. `t` is any table that is `kql_named`
/// after `\`: `kql_escapes()`'s, the one `kql_string` writes with.
pub proof fn lemma_kql_value_written(t: Escapes, value: Seq<char>)
    requires
        t.escape == '\\',
        t.named@ == kql_named(),
    ensures
        kql_value_from(vstd::utf8::encode_utf8(kql_body(value)), 0) == vstd::utf8::encode_utf8(
            value,
        ),
{
    reveal_with_fuel(code_of, 2);
    assert(well_formed(t));
    escape::lemma_read_written(t, value);
    lemma_kql_written(t, value);
    let body = written(t, value);
    let e = vstd::utf8::encode_utf8(body);
    assert(e.subrange(0, e.len() as int) =~= e);
    lemma_kql_value_agrees(t, body, value, e, 0);
    assert(kql_value_from(e, e.len() as int) =~= Seq::<u8>::empty());
    assert(vstd::utf8::encode_utf8(value) + Seq::<u8>::empty() =~= vstd::utf8::encode_utf8(value));
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{kql_body_value, kql_string};

    /// The character decoder `kql_body_value` replaced (#2927), as
    /// `string_token_value` read a plain body before it.
    fn old_body_value(inner: &str) -> String {
        let mut out = String::with_capacity(inner.len());
        let mut chars = inner.chars();
        while let Some(c) = chars.next() {
            match c {
                '\\' => match chars.next() {
                    Some('n') => out.push('\n'),
                    Some('t') => out.push('\t'),
                    Some('r') => out.push('\r'),
                    Some(other) => out.push(other),
                    None => out.push('\\'),
                },
                c => out.push(c),
            }
        }
        out
    }

    /// Every body of up to five characters from an alphabet of the escape
    /// letters, both quotes, a plain letter and characters of two and four
    /// bytes (a backslash before one keeps it) reads as it did.
    #[test]
    fn the_proved_decoder_reads_every_body_as_the_old_one() {
        let alphabet = ['\\', 'n', 't', 'r', '"', '\'', 'q', 'é', '😀'];
        let mut bodies = vec![String::new()];
        let mut level = bodies.clone();
        for _ in 0..5 {
            level = level
                .iter()
                .flat_map(|b| alphabet.iter().map(move |c| format!("{b}{c}")))
                .collect();
            bodies.extend(level.iter().cloned());
        }
        assert_eq!(bodies.len(), (0..=5).map(|n| 9_usize.pow(n)).sum::<usize>());
        for body in &bodies {
            assert_eq!(kql_body_value(body), old_body_value(body), "{body:?}");
        }
    }

    /// `kql_string`'s body reads back as its text (`lemma_kql_value_written`).
    #[test]
    fn a_written_body_reads_back() {
        for text in ["", "a\"b", "\\", "line\nfeed\r\ttab", "\\n", "é😀\\\""] {
            let literal = kql_string(text);
            let body = literal
                .strip_prefix('"')
                .and_then(|l| l.strip_suffix('"'))
                .unwrap_or_default();
            assert_eq!(kql_body_value(body), text, "{literal:?}");
        }
    }
}
