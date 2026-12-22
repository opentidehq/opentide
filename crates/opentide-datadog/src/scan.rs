//! The lexer's scans, proved with Verus (#2711, `.agents/skills/verus/SKILL.md`):
//! each reads at most the bytes it takes and one more, so a hostile query
//! cannot make the lexer quadratic.
//!
//! The lexer's callbacks hand a kernel the text and the offset after what logos
//! matched, and bump by what it returns (trusted, docs/internal/proofs.md).
//! The scans work on bytes. Every byte they stop at is ASCII, so a stop is a
//! char boundary, and a multi-byte character's other bytes are no delimiter,
//! so a byte at a time reads what a character at a time did.
//!
//! - [`word_end`]: the rest of a word, up to white space or a character a term
//!   cannot hold unescaped.
//! - [`escape_end`]: the one character a backslash takes.
//! - [`phrase_end`]: the rest of a phrase, a backslash taking the byte after it:
//!   the toolkit's quote scanner (`opentide_parse::quoted_body`, #2919). With
//!   no closing quote it runs to the end of the text, so it is read once.
//!
//! [`lemma_total`] bounds a whole lex: the callbacks read at most `len` bytes.

#[cfg(verus_keep_ghost)]
use opentide_parse::_VERUS_VERIFIED_quoted_body;
use opentide_parse::{ByteSet, Escape, QuoteRule, quoted_body};
#[cfg(verus_keep_ghost)]
use opentide_parse::{lemma_quoted, quoted_ref};
#[cfg(verus_keep_ghost)]
use opentide_spec::{lead_width, lemma_ascii_char, lemma_char_end};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{encode_utf8_valid_utf8, is_char_boundary, is_char_boundary_start_end_of_seq};

/// Whether `c` ends a word.
#[verus_spec(r => ensures r == stops_word(c))]
fn stops(c: u8) -> bool {
    c == 0x20
        || c == 0x09
        || c == 0x0D
        || c == 0x0A
        || c == 0x28
        || c == 0x29
        || c == 0x5B
        || c == 0x5D
        || c == 0x7B
        || c == 0x7D
        || c == 0x22
        || c == 0x3A
        || c == 0x5C
        || c == 0x21
        || c == 0x7E
        || c == 0x5E
        || c == 0x3C
        || c == 0x3E
        || c == 0x2A
        || c == 0x3F
        || c == 0x2C
}

/// A phrase's rule for the toolkit's quote scanner: `"`, a backslash taking the
/// byte after it, whatever it is, and no byte that stops it. A backslash's
/// byte at a time reads what its character at a time did: a longer
/// character's other bytes are never `"` or `\`.
#[verus_spec(r =>
    ensures
        r.delim == 0x22u8,
        r.escape is Backslash,
        r.stops@ == ISet::<u8>::empty(),
        r.unescaped@ == ISet::<u8>::empty(),
)]
fn phrase_rule() -> QuoteRule {
    QuoteRule {
        delim: b'"',
        escape: Escape::Backslash,
        stops: ByteSet::none(),
        unescaped: ByteSet::none(),
    }
}

/// The end of the rest of a word from `m`, and the bytes read: one for each
/// byte taken and the stop byte. The end is a char boundary: a stop byte is
/// ASCII.
#[cfg_attr(
    not(verus_keep_ghost),
    allow(
        unused_braces,
        reason = "`proof_with!` needs the block round a returned value; a build erases the macro"
    )
)]
#[verus_spec(r =>
    with
        -> r_ghost: Ghost<int>
    requires
        m <= text.spec_bytes().len(),
    ensures
        m <= r <= text.spec_bytes().len(),
        r as int == word_ref(text.spec_bytes(), m as int),
        r_ghost@ <= r - m + 1,
        is_char_boundary(text.spec_bytes(), r as int),
)]
pub fn word_end(text: &str, m: usize) -> usize {
    let b = text.as_bytes();
    let len = b.len();
    proof! {
        encode_utf8_valid_utf8(text@);
        is_char_boundary_start_end_of_seq(text.spec_bytes());
    }
    let mut i = m;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            m <= i <= len,
            len == b@.len(),
            b@ == text.spec_bytes(),
            vstd::utf8::valid_utf8(b@),
            word_ref(b@, i as int) == word_ref(b@, m as int),
        decreases len - i,
    ))]
    while i < len {
        if stops(b[i]) {
            proof! {
                lemma_ascii_char(b@, i as int);
            }
            return {
                proof_decl! { let ghost ghost_out = (i - m + 1) as int; }
                proof_with! { |= Ghost(ghost_out) }
                i
            };
        }
        i += 1;
    }
    proof_decl! { let ghost ghost_out = (i - m) as int; }
    proof_with! { |= Ghost(ghost_out) }
    i
}

/// The end of the character after a backslash (`m` is the offset after it),
/// none at the end of the text, and the bytes read: its first byte.
#[cfg_attr(
    not(verus_keep_ghost),
    allow(
        unused_braces,
        reason = "`proof_with!` needs the block round a returned value; a build erases the macro"
    )
)]
#[verus_spec(r =>
    with
        -> r_ghost: Ghost<int>
    requires
        m <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), m as int),
    ensures
        r is None <==> m == text.spec_bytes().len(),
        r matches Some(e) ==> m < e <= text.spec_bytes().len() && is_char_boundary(
            text.spec_bytes(),
            e as int,
        ),
        r_ghost@ <= 1,
)]
pub fn escape_end(text: &str, m: usize) -> Option<usize> {
    let b = text.as_bytes();
    if m >= b.len() {
        return {
            proof_with! { |= Ghost(0) }
            None
        };
    }
    proof! {
        encode_utf8_valid_utf8(text@);
        lemma_char_end(b@, m as int);
    }
    let lead = b[m];
    let width: usize = if lead < 0x80 {
        1
    } else if lead < 0xe0 {
        2
    } else if lead < 0xf0 {
        3
    } else {
        4
    };
    proof_with! { |= Ghost(1) }
    Some(m + width)
}

/// The end of a phrase after its opening quote at `m - 1`: `Some` after the
/// closing quote; with none, the end of the text. The scan is the toolkit's
/// (`opentide_parse::quoted_body`, #2919), with no memo: an unclosed phrase
/// takes the rest, so it is read once. The bytes read: at most one for each
/// byte taken, counted in the kernel's loop.
#[verus_spec(r =>
    with
        -> r_ghost: Ghost<int>
    requires
        m <= text.spec_bytes().len(),
    ensures
        (r.0, r.1 as int) == phrase_ref(text.spec_bytes(), m as int),
        m <= r.1 <= text.spec_bytes().len(),
        r_ghost@ <= r.1 - m,
        is_char_boundary(text.spec_bytes(), r.1 as int),
)]
pub fn phrase_end(text: &str, m: usize) -> (bool, usize) {
    let b = text.as_bytes();
    let rule = phrase_rule();
    proof_decl! { let tracked mut reads = Ghost(0int); }
    proof! {
        encode_utf8_valid_utf8(text@);
        is_char_boundary_start_end_of_seq(text.spec_bytes());
        lemma_phrase_kernel(b@, rule, m as int);
        assert(!rule.stops@.contains(rule.delim));
        lemma_quoted(b@, rule, m as int);
    }
    proof_with! { Tracked(&mut reads) }
    let call_1 = quoted_body(b, m, rule);
    match call_1 {
        Ok(end) => {
            proof! {
                lemma_ascii_char(b@, end as int - 1);
            }
            proof_decl! { let ghost reads_out = reads@; }
            proof_with! { |= Ghost(reads_out) }
            (true, end)
        }
        Err(_) => {
            proof_decl! { let ghost reads_out = reads@; }
            proof_with! { |= Ghost(reads_out) }
            (false, b.len())
        }
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The ASCII bytes that end a word: white space and the characters a term
/// cannot hold unescaped.
pub open spec fn stops_word(c: u8) -> bool {
    c == 0x20u8 || c == 0x09u8 || c == 0x0Du8 || c == 0x0Au8 || c == 0x28u8 || c == 0x29u8 || c
        == 0x5Bu8 || c == 0x5Du8 || c == 0x7Bu8 || c == 0x7Du8 || c == 0x22u8 || c == 0x3Au8 || c
        == 0x5Cu8 || c == 0x21u8 || c == 0x7Eu8 || c == 0x5Eu8 || c == 0x3Cu8 || c == 0x3Eu8 || c
        == 0x2Au8 || c == 0x3Fu8 || c == 0x2Cu8
}

/// Where the word's run from `i` ends: at the first stop byte, or the end.
pub open spec fn word_ref(b: Seq<u8>, i: int) -> int
    decreases b.len() - i,
{
    if 0 <= i < b.len() && !stops_word(b[i]) {
        word_ref(b, i + 1)
    } else {
        i
    }
}

/// Where a phrase's body from `i` ends (after its closing quote), or the end
/// of the text: a backslash takes the byte after it.
pub open spec fn phrase_ref(b: Seq<u8>, i: int) -> (bool, int)
    decreases
            if 0 <= i < b.len() {
                b.len() - i
            } else {
                0
            },
{
    if 0 <= i < b.len() {
        if b[i] == 0x22u8 {
            (true, i + 1)
        } else if b[i] == 0x5Cu8 {
            phrase_ref(b, i + 2)
        } else {
            phrase_ref(b, i + 1)
        }
    } else {
        (false, b.len() as int)
    }
}

/// The kernel's scan under a phrase's rule is `phrase_ref`: it closes after
/// the same quote, and a phrase it leaves unclosed runs to the end.
proof fn lemma_phrase_kernel(b: Seq<u8>, rule: QuoteRule, i: int)
    requires
        0 <= i,
        rule.delim == 0x22u8,
        rule.escape is Backslash,
        rule.stops@ == ISet::<u8>::empty(),
        rule.unescaped@ == ISet::<u8>::empty(),
    ensures
        quoted_ref(b, rule, i) matches Ok(e) ==> phrase_ref(b, i) == (true, e),
        quoted_ref(b, rule, i) is Err ==> phrase_ref(b, i) == (false, b.len() as int),
    decreases b.len() - i,
{
    if i < b.len() {
        assert(!rule.stops@.contains(b[i]));
        if b[i] == 0x5Cu8 {
            if i + 1 < b.len() {
                assert(!rule.unescaped@.contains(b[i + 1]));
                lemma_phrase_kernel(b, rule, i + 2);
            } else {
                // A backslash last takes nothing: the phrase runs to the end.
                assert(phrase_ref(b, i + 2) == (false, b.len() as int));
            }
        } else if b[i] != 0x22u8 {
            lemma_phrase_kernel(b, rule, i + 1);
        }
    }
}

/// A scan keeps the bound that the lexer's callbacks have read at most as many
/// bytes as it has passed: logos matched the first byte (up to `m > pos`), the
/// scan took the rest to `end`, and read at most `end - pos` bytes in all.
pub proof fn lemma_step(reads: int, pos: int, m: int, end: int, cost: int)
    requires
        reads <= pos,
        pos < m <= end,
        cost <= end - m + 1,
    ensures
        reads + cost <= end,
{
}

/// The lexer moving on keeps the bound.
pub proof fn lemma_move(reads: int, pos: int, pos_after: int)
    requires
        reads <= pos,
        pos <= pos_after,
    ensures
        reads <= pos_after,
{
}

/// Over a whole lex the callbacks read at most `len` bytes.
pub proof fn lemma_total(reads: int, len: int)
    requires
        reads <= len,
    ensures
        reads <= 1 * len,
{
}

} // verus!
