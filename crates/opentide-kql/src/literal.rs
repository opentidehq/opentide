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

use opentide_core::escape::{self, Escapes};
#[cfg(verus_keep_ghost)]
use opentide_core::escape::{code_of, escaped, well_formed, written};
use vstd::prelude::*;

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

/// The entries of [`kql_escapes`].
const KQL_NAMED: [(char, char); 5] = [('\\', '\\'), ('"', '"'), ('\n', 'n'), ('\r', 'r'), (
    '\t',
    't',
)];

/// KQL's escape table for a double-quoted string literal: a backslash, then
/// `\`, `"`, `n`, `r` or `t`.
///
/// Proved: the table is [`kql_named`] after `\`, and well formed.
pub fn kql_escapes() -> (t: Escapes)
    ensures
        t.escape == '\\',
        t.named@ == kql_named(),
        well_formed(t),
{
    let t = Escapes { escape: '\\', named: &KQL_NAMED };
    proof {
        assert(t.named@ =~= kql_named());
        reveal_with_fuel(code_of, 2);
    }
    t
}

/// The characters the writer puts for `c`: `\\`, `\"`, `\n`, `\r`, `\t`, or
/// `c` itself.
pub open spec fn kql_escape(c: char) -> Seq<char> {
    if c == '\\' {
        seq!['\\', '\\']
    } else if c == '"' {
        seq!['\\', '"']
    } else if c == '\n' {
        seq!['\\', 'n']
    } else if c == '\r' {
        seq!['\\', 'r']
    } else if c == '\t' {
        seq!['\\', 't']
    } else {
        seq![c]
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

/// The body is read back as the value, and ends where the closing quote
/// is, whatever follows it: no quote of the body ends it early.
proof fn lemma_kql_read_body(value: Seq<char>, rest: Seq<char>)
    ensures
        kql_read(kql_body(value) + seq!['"'] + rest) == Some((value, kql_body(value).len() + 1)),
    decreases value.len(),
{
    reveal_with_fuel(kql_read, 2);
    reveal_with_fuel(kql_body, 2);
    let text = kql_body(value) + seq!['"'] + rest;
    if value.len() == 0 {
        assert(kql_body(value) =~= Seq::<char>::empty());
        assert(text =~= seq!['"'] + rest);
        assert(text[0] == '"');
    } else {
        let c = value[0];
        let tail = value.skip(1);
        lemma_kql_read_body(tail, rest);
        let after = kql_body(tail) + seq!['"'] + rest;
        let e = kql_escape(c);
        assert(text =~= e + after);
        if c == '\\' || c == '"' || c == '\n' || c == '\r' || c == '\t' {
            assert(e.len() == 2);
            assert(text[0] == '\\');
            assert(text[1] == e[1]);
            assert(text.skip(2) =~= after);
            assert(kql_unescape(e[1]) == Some(c));
            assert(kql_body(value) =~= e + kql_body(tail));
            assert(seq![c] + tail =~= value);
        } else {
            assert(e =~= seq![c]);
            assert(text[0] == c);
            assert(text.skip(1) =~= after);
            assert(kql_body(value) =~= seq![c] + kql_body(tail));
            assert(seq![c] + tail =~= value);
        }
    }
}

/// The body of `value` holds no line break, whatever the value.
proof fn lemma_kql_body_one_line(value: Seq<char>)
    ensures
        forall|i: int|
            0 <= i < kql_body(value).len() ==> kql_body(value)[i] != '\n' && kql_body(value)[i]
                != '\r',
    decreases value.len(),
{
    reveal_with_fuel(kql_body, 2);
    if value.len() > 0 {
        lemma_kql_body_one_line(value.skip(1));
        let e = kql_escape(value[0]);
        let t = kql_body(value.skip(1));
        assert forall|i: int| 0 <= i < kql_body(value).len() implies kql_body(value)[i] != '\n'
            && kql_body(value)[i] != '\r' by {
            assert(kql_body(value) =~= e + t);
            if i >= e.len() {
                assert((e + t)[i] == t[i - e.len()]);
            } else {
                assert((e + t)[i] == e[i]);
            }
        }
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
    reveal_with_fuel(code_of, 6);
    let n = kql_named();
    assert(n.skip(1) =~= seq![('"', '"'), ('\n', 'n'), ('\r', 'r'), ('\t', 't')]);
    assert(n.skip(1).skip(1) =~= seq![('\n', 'n'), ('\r', 'r'), ('\t', 't')]);
    assert(n.skip(1).skip(1).skip(1) =~= seq![('\r', 'r'), ('\t', 't')]);
    assert(n.skip(1).skip(1).skip(1).skip(1) =~= seq![('\t', 't')]);
    assert(n.skip(1).skip(1).skip(1).skip(1).skip(1) =~= Seq::<(char, char)>::empty());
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

/// `value` as a double-quoted KQL string literal: `"`, `value` escaped by
/// [`kql_escapes`] (`\\`, `\"`, `\n`, `\r` and `\t` for the characters that
/// need them), `"`.
///
/// Proved: read as KQL reads a literal it gives `value` back and ends at its
/// last character, and it holds no line break, so the lexer reads one string
/// token (#2799, #2920).
pub fn kql_string(value: &str) -> (r: String)
    ensures
        r@ == seq!['"'] + kql_body(value@) + seq!['"'],
        kql_read(r@.skip(1)) == Some((value@, (r@.len() - 1) as nat)),
        forall|i: int| 0 <= i < r@.len() ==> r@[i] != '\n' && r@[i] != '\r',
{
    let t = kql_escapes();
    let mut out = String::new();
    out.push('"');
    escape::write_into(&t, value, &mut out);
    out.push('"');
    proof {
        lemma_kql_written(t, value@);
        let body = kql_body(value@);
        assert(out@ =~= seq!['"'] + body + seq!['"']);
        lemma_kql_read_body(value@, Seq::empty());
        assert((body + seq!['"'] + Seq::<char>::empty()) =~= out@.skip(1));
        lemma_kql_body_one_line(value@);
        assert forall|j: int| 0 <= j < out@.len() implies out@[j] != '\n' && out@[j] != '\r' by {
            if j > 0 && j < out@.len() - 1 {
                assert(out@[j] == body[j - 1]);
            }
        }
    }
    out
}

} // verus!
