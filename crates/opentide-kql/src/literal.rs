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
use opentide_core::escape::{code_of, escaped, named_by, no_bare, read, well_formed, written};
use opentide_core::std_specs::string_with_capacity;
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
/// Proved: the table is `kql_named` after `\`, and well formed.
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
    let mut out = string_with_capacity(value.len().saturating_add(2));
    out.push('"');
    escape::write_into(&t, value, &mut out);
    out.push('"');
    proof {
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

} // verus!
