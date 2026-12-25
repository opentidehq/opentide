//! LEQL's quoted strings, read and written (leql-1.0, L2 and L9): double, single and triple
//! single quotes. Inside quotes a `\` is an ordinary byte and there is no escape for the
//! closing quote.
//!
//! The scan of one quote is the toolkit's (`opentide_parse::quoted_body` under
//! `Escape::Verbatim`); what is LEQL's own is the triple quote.
//!
//! Proved with Verus, for every text:
//!
//! - [`string_len`] answers as `scan_spec`, the plain reference: the end after the first closing
//!   quote (the first `'''` for a triple), or the whole text and unclosed; the end is inside
//!   the text and on a char boundary, so an unclosed string is one token from where it starts.
//! - [`body`] is the text between the quotes of a token the scan closes at its end, and `None`
//!   otherwise.
//! - [`write_value`] refuses a value exactly when no quote style fits it (`fits`), and what it
//!   writes, whatever text follows, scans as one string that ends where the written text ends
//!   and whose body is the value.

use opentide_core::text::cut;
#[cfg(verus_keep_ghost)]
use opentide_parse::_VERUS_VERIFIED_quoted_body;
use opentide_parse::{ByteSet, Escape, QuoteRule, quoted_body};
#[cfg(verus_keep_ghost)]
use opentide_parse::{quoted_ref, res};
#[cfg(verus_keep_ghost)]
use opentide_spec::{lemma_ascii_byte, lemma_ascii_char};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{
    encode_utf8, encode_utf8_concat, encode_utf8_valid_utf8, is_ascii_chars_encode_utf8,
    is_char_boundary_start_end_of_seq,
};

/// The rule of a string quoted with `quote`: no escape.
#[verus_spec(r =>
    requires
        quote == 0x22u8 || quote == 0x27u8,
    ensures
        r.delim == quote,
        r.escape == Escape::Verbatim,
        r.stops@ == ISet::<u8>::empty(),
        r.unescaped@ == ISet::<u8>::empty(),
)]
fn rule(quote: u8) -> QuoteRule {
    QuoteRule {
        delim: quote,
        escape: Escape::Verbatim,
        stops: ByteSet::none(),
        unescaped: ByteSet::none(),
    }
}

/// The index after the first `quote` at or after `from`.
#[inline]
#[expect(
    clippy::manual_ok_err,
    reason = "Verus has no specification of `Result::ok`"
)]
#[verus_spec(r =>
    requires
        quote == 0x22u8 || quote == 0x27u8,
        from <= b@.len(),
    ensures
        match r {
            Some(e) => first_quote(b@, quote, from as int) == Some(e as int),
            None => first_quote(b@, quote, from as int) is None,
        },
)]
fn next_quote(b: &[u8], from: usize, quote: u8) -> Option<usize> {
    let rule = rule(quote);
    proof_decl! { let tracked mut reads: Ghost<int> = Ghost(0); }
    proof! {
        assert(rule.wf());
        lemma_quoted_ref_first(b@, rule, from as int);
    }
    proof_with! { Tracked(&mut reads) }
    let found = quoted_body(b, from, rule);
    match found {
        Ok(end) => Some(end),
        Err(_) => None,
    }
}

/// The index after the first `'''` at or after `from`: the quote scan, again and again, until
/// two more quotes follow one.
#[inline]
#[verus_spec(r =>
    requires
        from <= b@.len(),
    ensures
        match r {
            Some(e) => first_triple(b@, from as int) == Some(e as int),
            None => first_triple(b@, from as int) is None,
        },
)]
fn next_triple(b: &[u8], from: usize) -> Option<usize> {
    let len = b.len();
    let mut at = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == b@.len(),
            from <= at <= len,
            first_triple(b@, at as int) == first_triple(b@, from as int),
        decreases len - at,
    ))]
    loop {
        let found = next_quote(b, at, 0x27);
        #[expect(clippy::question_mark, reason = "the `else` arm carries a proof")]
        let Some(end) = found else {
            proof! { lemma_no_quote_no_triple(b@, at as int); }
            return None;
        };
        proof! {
            lemma_first_quote(b@, 0x27u8, at as int);
            lemma_skip_to_quote(b@, at as int, end as int - 1);
        }
        // `end - 1` is a quote; a triple is that one and the two after it.
        if len - end >= 2 && b[end] == 0x27 && b[end + 1] == 0x27 {
            proof! { assert(triple_at(b@, end as int - 1)); }
            return Some(end + 2);
        }
        proof! { assert(!triple_at(b@, end as int - 1)); }
        at = end;
    }
}

/// How long the string at the start of `s` is, and whether it closes: an unclosed one takes
/// the rest of the text.
#[inline]
#[verus_spec(r =>
    requires
        s.spec_bytes().len() > 0,
        s.spec_bytes()[0] == 0x22u8 || s.spec_bytes()[0] == 0x27u8,
    ensures
        r.0 as int == scan_spec(s.spec_bytes()).0,
        r.1 == scan_spec(s.spec_bytes()).1,
        0 < r.0 <= s.spec_bytes().len(),
        vstd::utf8::is_char_boundary(s.spec_bytes(), r.0 as int),
)]
pub(crate) fn string_len(s: &str) -> (usize, bool) {
    let b = s.as_bytes();
    let len = b.len();
    proof! {
        encode_utf8_valid_utf8(s@);
        is_char_boundary_start_end_of_seq(s.spec_bytes());
    }
    let triple = len >= 3 && b[0] == 0x27 && b[1] == 0x27 && b[2] == 0x27;
    let end = if triple {
        next_triple(b, 3)
    } else {
        next_quote(b, 1, b[0])
    };
    match end {
        Some(end) => {
            proof! {
                if triple {
                    lemma_first_triple(b@, 3);
                } else {
                    lemma_first_quote(b@, b@[0], 1);
                }
                lemma_ascii_char(b@, end as int - 1);
            }
            (end, true)
        }
        None => (len, false),
    }
}

/// The text between the quotes of `token`, when `token` is one whole closed string.
#[verus_spec(r =>
    ensures
        match r {
            Some(body) => closed_whole(token.spec_bytes()) && body.spec_bytes() =~= body_spec(
                token.spec_bytes(),
            ),
            None => !closed_whole(token.spec_bytes()),
        },
)]
pub(crate) fn body(token: &str) -> Option<&str> {
    let b = token.as_bytes();
    if b.is_empty() || !(b[0] == 0x22 || b[0] == 0x27) {
        return None;
    }
    let (end, closed) = string_len(token);
    if !closed || end != b.len() {
        return None;
    }
    let quotes: usize = if b.len() >= 3 && b[0] == 0x27 && b[1] == 0x27 && b[2] == 0x27 {
        3
    } else {
        1
    };
    proof! {
        encode_utf8_valid_utf8(token@);
        if quotes == 3 {
            lemma_first_triple(b@, 3);
            lemma_ascii_char(b@, 2);
            lemma_ascii_char(b@, end as int - 3);
        } else {
            lemma_first_quote(b@, b@[0], 1);
            lemma_ascii_char(b@, 0);
            lemma_ascii_char(b@, end as int - 1);
        }
    }
    Some(cut(token, quotes, b.len() - quotes))
}

/// Whether `value` holds the char `wanted`.
#[expect(
    clippy::while_let_loop,
    reason = "Verus has no `while let`: the loop carries its invariants"
)]
#[verus_spec(r => ensures r == value@.contains(wanted))]
fn holds(value: &str, wanted: char) -> bool {
    let mut chars = value.chars();
    proof_decl! { let ghost t = value@; let ghost mut i: int = 0; }
    proof! { assert(t.skip(0) =~= t); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t == value@,
            0 <= i <= t.len(),
            chars.remaining() == t.skip(i),
            forall|k: int| 0 <= k < i ==> #[trigger] t[k] != wanted,
        ensures
            i == t.len(),
        decreases t.len() - i,
    ))]
    loop {
        let Some(c) = chars.next() else {
            break;
        };
        proof! { assert(c == t[i]); }
        if c == wanted {
            return true;
        }
        proof! { i = i + 1; }
    }
    false
}

/// Whether `value` holds `'''`, and whether it ends with `'`.
#[expect(
    clippy::while_let_loop,
    reason = "Verus has no `while let`: the loop carries its invariants"
)]
#[verus_spec(r =>
    ensures
        r.0 == has_triple(value@),
        r.1 == (value@.len() > 0 && value@.last() == '\''),
)]
fn quote_runs(value: &str) -> (bool, bool) {
    let mut chars = value.chars();
    // The quotes that end what is read, counted up to three.
    let mut run: u8 = 0;
    let mut triple = false;
    proof_decl! { let ghost t = value@; let ghost mut i: int = 0; }
    proof! { assert(t.skip(0) =~= t); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t == value@,
            0 <= i <= t.len(),
            chars.remaining() == t.skip(i),
            run <= 3,
            run <= i,
            run >= 1 <==> i >= 1 && t[i - 1] == '\'',
            run >= 2 <==> i >= 2 && t[i - 1] == '\'' && t[i - 2] == '\'',
            run >= 3 <==> i >= 3 && t[i - 1] == '\'' && t[i - 2] == '\'' && t[i - 3] == '\'',
            triple == exists|k: int| 0 <= k && k + 3 <= i && #[trigger] triple_chars(t, k),
        ensures
            i == t.len(),
        decreases t.len() - i,
    ))]
    loop {
        let Some(c) = chars.next() else {
            break;
        };
        proof! { assert(c == t[i]); }
        if c == '\'' {
            if run < 3 {
                run += 1;
            }
        } else {
            run = 0;
        }
        proof_decl! { let ghost before = triple; }
        if run >= 3 {
            triple = true;
        }
        proof! {
            assert(triple == exists|k: int| 0 <= k && k + 3 <= i + 1 && #[trigger] triple_chars(t, k))
            by {
                if triple && !before {
                    assert(triple_chars(t, i - 2));
                }
                if exists|k: int| 0 <= k && k + 3 <= i + 1 && #[trigger] triple_chars(t, k) {
                    let k = choose|k: int| 0 <= k && k + 3 <= i + 1 && #[trigger] triple_chars(t, k);
                    if k + 3 <= i {
                        assert(before);
                    } else {
                        assert(run >= 3);
                    }
                }
            }
            i = i + 1;
        }
    }
    (triple, run >= 1)
}

/// `value` between `quotes`.
#[verus_spec(r => ensures r@ == quotes@ + value@ + quotes@)]
fn around(quotes: &str, value: &str) -> String {
    let mut out = String::new();
    out.append(quotes);
    out.append(value);
    out.append(quotes);
    out
}

/// `value` as a LEQL string: in double quotes when it holds no `"`, else in single quotes when
/// it holds no `'`, else in triple quotes when it holds no `'''` and does not end with `'`.
/// `None` for any other value, which no quote style writes (an exclusion on it is
/// `exclusion_unsupported`).
#[must_use]
#[verus_spec(r =>
    ensures
        r is None == !fits(value@),
        r matches Some(w) ==> forall|rest: Seq<u8>| #[trigger]
            scan_spec(encode_utf8(w@) + rest) == (encode_utf8(w@).len() as int, true),
        r matches Some(w) ==> body_spec(encode_utf8(w@)) =~= encode_utf8(value@),
        r matches Some(w) ==> closed_whole(encode_utf8(w@)),
)]
pub fn write_value(value: &str) -> Option<String> {
    proof_decl! { let ghost v = value@; }
    proof! {
        reveal_strlit("\"");
        reveal_strlit("'");
        reveal_strlit("'''");
    }
    if !holds(value, '"') {
        let w = around("\"", value);
        proof! {
            assert(w@ =~= seq!['"'] + v + seq!['"']);
            lemma_single(v, '"', 0x22u8);
        }
        return Some(w);
    }
    if !holds(value, '\'') {
        let w = around("'", value);
        proof! {
            assert(w@ =~= seq!['\''] + v + seq!['\'']);
            // A value that holds a `"` is not empty, and starts with no `'`.
            assert(v.len() > 0);
            assert(v[0] != '\'');
            lemma_single(v, '\'', 0x27u8);
        }
        return Some(w);
    }
    let (triple, ends) = quote_runs(value);
    if triple || ends {
        return None;
    }
    let w = around("'''", value);
    proof! {
        assert(w@ =~= seq!['\'', '\'', '\''] + v + seq!['\'', '\'', '\'']);
        lemma_triple(v);
    }
    Some(w)
}

// The contract: the plain readers the code is proved against, and the lemmas. Ghost only,
// erased from a normal build.
verus! {

/// The index after the first `q` at or after `i`.
pub open spec fn first_quote(b: Seq<u8>, q: u8, i: int) -> Option<int>
    decreases b.len() - i,
{
    if i < 0 || i >= b.len() {
        None
    } else if b[i] == q {
        Some(i + 1)
    } else {
        first_quote(b, q, i + 1)
    }
}

/// Whether `'''` starts at `i`.
pub open spec fn triple_at(b: Seq<u8>, i: int) -> bool {
    0 <= i && i + 3 <= b.len() && b[i] == 0x27u8 && b[i + 1] == 0x27u8 && b[i + 2] == 0x27u8
}

/// The index after the first `'''` at or after `i`.
pub open spec fn first_triple(b: Seq<u8>, i: int) -> Option<int>
    decreases b.len() - i,
{
    if i < 0 || i >= b.len() {
        None
    } else if triple_at(b, i) {
        Some(i + 3)
    } else {
        first_triple(b, i + 1)
    }
}

/// The reference scan of the string at the start of `b`: where it ends, and whether it closes.
pub open spec fn scan_spec(b: Seq<u8>) -> (int, bool) {
    let end = if triple_at(b, 0) {
        first_triple(b, 3)
    } else {
        first_quote(b, b[0], 1)
    };
    match end {
        Some(e) => (e, true),
        None => (b.len() as int, false),
    }
}

/// Whether `b` is one closed string and nothing else.
pub open spec fn closed_whole(b: Seq<u8>) -> bool {
    b.len() > 0 && (b[0] == 0x22u8 || b[0] == 0x27u8) && scan_spec(b) == (b.len() as int, true)
}

/// The bytes between the quotes of a closed string.
pub open spec fn body_spec(b: Seq<u8>) -> Seq<u8> {
    if triple_at(b, 0) {
        b.subrange(3, b.len() - 3)
    } else {
        b.subrange(1, b.len() - 1)
    }
}

/// Whether `'''` is in the chars at `k`.
pub open spec fn triple_chars(v: Seq<char>, k: int) -> bool {
    v[k] == '\'' && v[k + 1] == '\'' && v[k + 2] == '\''
}

/// Whether `v` holds `'''`.
pub open spec fn has_triple(v: Seq<char>) -> bool {
    exists|k: int| 0 <= k && k + 3 <= v.len() && #[trigger] triple_chars(v, k)
}

/// Whether some quote style writes `v`.
pub open spec fn fits(v: Seq<char>) -> bool {
    !v.contains('"') || !v.contains('\'') || (!has_triple(v) && !(v.len() > 0 && v.last() == '\''))
}

/// The kernel's scan with no escape and no stop byte is `first_quote`.
proof fn lemma_quoted_ref_first(b: Seq<u8>, rule: QuoteRule, i: int)
    requires
        rule.escape == Escape::Verbatim,
        rule.stops@ == ISet::<u8>::empty(),
        0 <= i <= b.len(),
    ensures
        res_opt(quoted_ref(b, rule, i)) == first_quote(b, rule.delim, i),
    decreases b.len() - i,
{
    if i < b.len() && b[i] != rule.delim {
        lemma_quoted_ref_first(b, rule, i + 1);
    }
}

/// The end a scan answers, when it closed.
pub open spec fn res_opt(r: Result<int, int>) -> Option<int> {
    match r {
        Ok(e) => Some(e),
        Err(_) => None,
    }
}

/// What `first_quote` answers: a quote just before the end, and none before it.
proof fn lemma_first_quote(b: Seq<u8>, q: u8, i: int)
    requires
        0 <= i <= b.len(),
    ensures
        match first_quote(b, q, i) {
            Some(e) => i < e <= b.len() && b[e - 1] == q && forall|k: int|
                i <= k < e - 1 ==> #[trigger] b[k] != q,
            None => forall|k: int| i <= k < b.len() ==> #[trigger] b[k] != q,
        },
    decreases b.len() - i,
{
    if i < b.len() && b[i] != q {
        lemma_first_quote(b, q, i + 1);
    }
}

/// What `first_triple` answers ends inside the text, on a quote.
proof fn lemma_first_triple(b: Seq<u8>, i: int)
    requires
        0 <= i,
    ensures
        first_triple(b, i) matches Some(e) ==> i + 3 <= e <= b.len() && triple_at(b, e - 3),
    decreases b.len() - i,
{
    if i < b.len() && !triple_at(b, i) {
        lemma_first_triple(b, i + 1);
    }
}

/// No quote from `i`: no triple from there.
proof fn lemma_no_quote_no_triple(b: Seq<u8>, i: int)
    requires
        0 <= i <= b.len(),
        first_quote(b, 0x27u8, i) is None,
    ensures
        first_triple(b, i) is None,
    decreases b.len() - i,
{
    if i < b.len() {
        lemma_no_quote_no_triple(b, i + 1);
    }
}

/// No quote in `i..q`: the first triple from `i` is the first from `q`.
proof fn lemma_skip_to_quote(b: Seq<u8>, i: int, q: int)
    requires
        0 <= i <= q < b.len(),
        forall|k: int| i <= k < q ==> #[trigger] b[k] != 0x27u8,
    ensures
        first_triple(b, i) == first_triple(b, q),
    decreases q - i,
{
    if i < q {
        assert(!triple_at(b, i));
        lemma_skip_to_quote(b, i + 1, q);
    }
}

/// A char's quote is one byte of its own: `v` without the char `c` has no byte of it.
proof fn lemma_no_byte(v: Seq<char>, c: char, q: u8)
    requires
        !v.contains(c),
        c as u32 == q as u32,
        q < 0x80u8,
    ensures
        forall|k: int| 0 <= k < encode_utf8(v).len() ==> #[trigger] encode_utf8(v)[k] != q,
{
    assert forall|k: int| 0 <= k < encode_utf8(v).len() implies #[trigger] encode_utf8(v)[k]
        != q by {
        if encode_utf8(v)[k] == q {
            opentide_spec::lemma_encode_utf8_len(v);
            lemma_ascii_byte(v, k);
            let at = opentide_spec::chars_within(v, k as nat) as int;
            opentide_spec::lemma_chars_within(v, k as nat);
            opentide_spec::lemma_chars_within(v, (k + 1) as nat);
            assert(v[at] == c);
        }
    }
}

/// The bytes of a value between two one-byte quotes.
proof fn lemma_around_one(v: Seq<char>, c: char, q: u8)
    requires
        c as u32 == q as u32,
        q < 0x80u8,
    ensures
        encode_utf8(seq![c] + v + seq![c]) == seq![q] + encode_utf8(v) + seq![q],
{
    let one = seq![c];
    is_ascii_chars_encode_utf8(one);
    assert(encode_utf8(one) =~= seq![q]);
    encode_utf8_concat(one, v);
    encode_utf8_concat(one + v, one);
}

/// `v` in single bytes of quotes reads back.
proof fn lemma_single(v: Seq<char>, c: char, q: u8)
    requires
        (c == '"' && q == 0x22u8) || (c == '\'' && q == 0x27u8),
        !v.contains(c),
        q == 0x27u8 ==> v.len() > 0,
    ensures
        ({
            let w = encode_utf8(seq![c] + v + seq![c]);
            &&& forall|rest: Seq<u8>| #[trigger] scan_spec(w + rest) == (w.len() as int, true)
            &&& body_spec(w) =~= encode_utf8(v)
            &&& closed_whole(w)
        }),
{
    let e = encode_utf8(v);
    let w = encode_utf8(seq![c] + v + seq![c]);
    lemma_around_one(v, c, q);
    lemma_no_byte(v, c, q);
    if q == 0x27u8 {
        opentide_spec::lemma_encode_utf8_len(v);
        assert(v.len() > 0);
        assert(e.len() > 0) by {
            assert(encode_utf8(v).len() >= 1) by {
                vstd::utf8::lemma_encode_utf8_len_strictly_monotonic(v, 0, v.len() as int);
                assert(v.take(0) =~= Seq::<char>::empty());
                assert(v.take(v.len() as int) =~= v);
            }
        }
    }
    assert forall|rest: Seq<u8>| #[trigger] scan_spec(w + rest) == (w.len() as int, true) by {
        let b = w + rest;
        assert(b[0] == q);
        if q == 0x27u8 {
            assert(b[1] == e[0]);
        }
        assert(!triple_at(b, 0));
        lemma_first_at(b, q, 1, w.len() as int - 1);
    }
    assert(w + Seq::<u8>::empty() =~= w);
    assert(scan_spec(w + Seq::<u8>::empty()) == (w.len() as int, true));
    assert(!triple_at(w, 0)) by {
        if q == 0x27u8 {
            assert(w[1] == e[0]);
        }
    }
    assert(body_spec(w) =~= e);
}

/// The first `q` from `i` is the one at `p`, when none is between.
proof fn lemma_first_at(b: Seq<u8>, q: u8, i: int, p: int)
    requires
        0 <= i <= p < b.len(),
        b[p] == q,
        forall|k: int| i <= k < p ==> #[trigger] b[k] != q,
    ensures
        first_quote(b, q, i) == Some(p + 1),
    decreases p - i,
{
    if i < p {
        lemma_first_at(b, q, i + 1, p);
    }
}

/// The first triple from `i` is the one at `p`, when none starts between.
proof fn lemma_triple_first_at(b: Seq<u8>, i: int, p: int)
    requires
        0 <= i <= p,
        triple_at(b, p),
        forall|k: int| i <= k < p ==> !#[trigger] triple_at(b, k),
    ensures
        first_triple(b, i) == Some(p + 3),
    decreases p - i,
{
    if i < p {
        lemma_triple_first_at(b, i + 1, p);
    }
}

/// `v` in triple quotes reads back, when it holds no `'''` and does not end with `'`.
proof fn lemma_triple(v: Seq<char>)
    requires
        !has_triple(v),
        !(v.len() > 0 && v.last() == '\''),
    ensures
        ({
            let w = encode_utf8(seq!['\'', '\'', '\''] + v + seq!['\'', '\'', '\'']);
            &&& forall|rest: Seq<u8>| #[trigger] scan_spec(w + rest) == (w.len() as int, true)
            &&& body_spec(w) =~= encode_utf8(v)
            &&& closed_whole(w)
        }),
{
    let e = encode_utf8(v);
    let three = seq!['\'', '\'', '\''];
    let w = encode_utf8(three + v + three);
    is_ascii_chars_encode_utf8(three);
    assert(encode_utf8(three) =~= seq![0x27u8, 0x27u8, 0x27u8]);
    encode_utf8_concat(three, v);
    encode_utf8_concat(three + v, three);
    assert(w =~= seq![0x27u8, 0x27u8, 0x27u8] + e + seq![0x27u8, 0x27u8, 0x27u8]);
    opentide_spec::lemma_encode_utf8_len(v);
    let end = 3 + e.len() as int;
    assert forall|rest: Seq<u8>| #[trigger] scan_spec(w + rest) == (w.len() as int, true) by {
        let b = w + rest;
        assert(triple_at(b, 0));
        assert(triple_at(b, end));
        assert forall|k: int| 3 <= k < end implies !#[trigger] triple_at(b, k) by {
            if triple_at(b, k) {
                let p = k - 3;
                assert(b[k] == e[p]);
                // The last byte of `v` is not a quote, so the three are all in `v`.
                lemma_ends(v);
                if p + 1 == e.len() {
                    assert(e[p] == 0x27u8);
                } else if p + 2 == e.len() {
                    assert(e[p + 1] == b[k + 1]);
                    assert(e[p + 1] == 0x27u8);
                } else {
                    assert(e[p + 1] == b[k + 1]);
                    assert(e[p + 2] == b[k + 2]);
                    lemma_three_bytes(v, p);
                }
            }
        }
        lemma_triple_first_at(b, 3, end);
    }
    assert(w + Seq::<u8>::empty() =~= w);
    assert(scan_spec(w + Seq::<u8>::empty()) == (w.len() as int, true));
    assert(triple_at(w, 0));
    assert(body_spec(w) =~= e);
}

/// A text that does not end with `'` has no quote as its last byte.
proof fn lemma_ends(v: Seq<char>)
    requires
        !(v.len() > 0 && v.last() == '\''),
    ensures
        encode_utf8(v).len() > 0 ==> encode_utf8(v)[encode_utf8(v).len() - 1] != 0x27u8,
{
    let e = encode_utf8(v);
    if e.len() > 0 && e[e.len() - 1] == 0x27u8 {
        let p = e.len() - 1;
        opentide_spec::lemma_encode_utf8_len(v);
        lemma_ascii_byte(v, p);
        let k = opentide_spec::chars_within(v, p as nat) as int;
        opentide_spec::lemma_chars_within(v, p as nat);
        // The last byte ends the text: every char is within its bytes.
        assert(opentide_spec::chars_within(v, (p + 1) as nat) == v.len());
        assert(k == v.len() - 1);
        assert(v.last() == v[k]);
    }
}

/// Three quote bytes at `p` are three quote chars.
proof fn lemma_three_bytes(v: Seq<char>, p: int)
    requires
        0 <= p,
        p + 3 <= encode_utf8(v).len(),
        encode_utf8(v)[p] == 0x27u8,
        encode_utf8(v)[p + 1] == 0x27u8,
        encode_utf8(v)[p + 2] == 0x27u8,
    ensures
        has_triple(v),
{
    opentide_spec::lemma_encode_utf8_len(v);
    lemma_ascii_byte(v, p);
    lemma_ascii_byte(v, p + 1);
    lemma_ascii_byte(v, p + 2);
    let k = opentide_spec::chars_within(v, p as nat) as int;
    opentide_spec::lemma_chars_within(v, p as nat);
    opentide_spec::lemma_chars_within(v, (p + 3) as nat);
    assert(triple_chars(v, k));
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{body, string_len, write_value};

    /// Every string of up to five of the pieces that matter.
    fn small_values() -> Vec<String> {
        let pieces = ["", "a", "\"", "'", "''", "\\", "é", " "];
        let mut all = vec![String::new()];
        let mut layer = vec![String::new()];
        for _ in 0..5 {
            layer = layer
                .iter()
                .flat_map(|head| pieces.iter().map(move |p| format!("{head}{p}")))
                .collect();
            layer.sort();
            layer.dedup();
            all.extend(layer.iter().cloned());
        }
        all
    }

    /// What the proof says, run: a written value reads back, and a refused one has no style.
    #[test]
    fn a_written_value_reads_back_and_a_refused_one_has_no_style() {
        for value in small_values() {
            match write_value(&value) {
                Some(written) => {
                    for rest in ["", ")", "'", "\""] {
                        let text = format!("{written}{rest}");
                        assert_eq!(string_len(&text), (written.len(), true), "{text}");
                    }
                    assert_eq!(body(&written), Some(value.as_str()), "{written}");
                }
                None => {
                    for quote in ["\"", "'", "'''"] {
                        let text = format!("{quote}{value}{quote}");
                        assert_ne!(body(&text), Some(value.as_str()), "{text}");
                    }
                }
            }
        }
    }

    #[test]
    fn the_quote_styles() {
        for (value, written) in [
            (r"C:\Windows", Some(r#""C:\Windows""#)),
            (r#"a"b"#, Some(r#"'a"b'"#)),
            (r#"a'"b"#, Some(r#"'''a'"b'''"#)),
            (r#"''"a"#, Some(r#"'''''"a'''"#)),
            (r#""'"#, None),
            (r#""'''a"#, None),
            ("", Some(r#""""#)),
        ] {
            assert_eq!(write_value(value).as_deref(), written, "{value}");
        }
    }

    #[test]
    fn an_unclosed_string_takes_the_rest() {
        for text in ["\"a", "'a\\'x", "'''a''", "\"", "'"] {
            let closed = text == "'a\\'x";
            let (len, was) = string_len(text);
            assert_eq!(was, closed, "{text}");
            assert_eq!(len, if closed { 4 } else { text.len() }, "{text}");
        }
        assert_eq!(body("'a'b"), None);
        assert_eq!(body("a"), None);
        assert_eq!(body(""), None);
    }
}
