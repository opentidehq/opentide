//! Byte offsets into a text's UTF-8 encoding, for the proofs (#2644): the
//! offset of each character, which are exactly the encoding's character
//! boundaries, the bytes around one, and where a text's encoding occurs in
//! another's. Proof only: a normal build erases all of it.

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{
    char_is_scalar, char_u32_cast, decode_first_codepoint, decode_first_scalar, encode_scalar,
    encode_utf8, encode_utf8_concat, encode_utf8_first_scalar, encode_utf8_push,
    encode_utf8_valid_utf8, is_char_boundary, is_char_boundary_iff_not_is_continuation_byte,
    lemma_encode_utf8_len_strictly_monotonic, length_of_first_scalar, pop_first_scalar,
    valid_first_scalar,
};

verus! {


/// The byte offset of the `k`th character of `t`.
pub(crate) open spec fn off(t: Seq<char>, k: int) -> int {
    encode_utf8(t.take(k)).len() as int
}

pub(crate) proof fn lemma_off_cons(t: Seq<char>, k: int)
    requires
        1 <= k <= t.len(),
    ensures
        off(t, k) == encode_scalar(t[0] as u32).len() + off(t.drop_first(), k - 1),
{
    assert(t.take(k).drop_first() =~= t.drop_first().take(k - 1));
}

pub(crate) proof fn lemma_split(t: Seq<char>, k: int)
    requires
        0 <= k <= t.len(),
    ensures
        encode_utf8(t) == encode_utf8(t.take(k)) + encode_utf8(t.skip(k)),
        0 <= off(t, k) <= encode_utf8(t).len(),
        encode_utf8(t).take(off(t, k)) == encode_utf8(t.take(k)),
        encode_utf8(t).skip(off(t, k)) == encode_utf8(t.skip(k)),
{
    assert(t =~= t.take(k) + t.skip(k));
    encode_utf8_concat(t.take(k), t.skip(k));
    let a = encode_utf8(t.take(k));
    let b = encode_utf8(t.skip(k));
    assert((a + b).take(a.len() as int) =~= a);
    assert((a + b).skip(a.len() as int) =~= b);
}

pub(crate) proof fn lemma_first(t: Seq<char>)
    requires
        t.len() > 0,
    ensures
        encode_utf8(t) == encode_scalar(t[0] as u32) + encode_utf8(t.drop_first()),
        valid_first_scalar(encode_utf8(t)),
        length_of_first_scalar(encode_utf8(t)) == encode_scalar(t[0] as u32).len(),
        pop_first_scalar(encode_utf8(t)) == encode_utf8(t.drop_first()),
        1 <= encode_scalar(t[0] as u32).len() <= 4,
{
    encode_utf8_first_scalar(t);
    let w = encode_scalar(t[0] as u32).len() as int;
    assert(encode_utf8(t).skip(w) =~= encode_utf8(t.drop_first()));
}

/// Every character's offset is a boundary.
pub(crate) proof fn lemma_offset_boundary(t: Seq<char>, k: int)
    requires
        0 <= k <= t.len(),
    ensures
        is_char_boundary(encode_utf8(t), off(t, k)),
    decreases k,
{
    encode_utf8_valid_utf8(t);
    if k == 0 {
        assert(t.take(0) =~= Seq::<char>::empty());
    } else {
        lemma_first(t);
        lemma_off_cons(t, k);
        lemma_split(t, k);
        lemma_offset_boundary(t.drop_first(), k - 1);
    }
}

/// Every boundary is a character's offset.
pub(crate) proof fn lemma_boundary_offset(t: Seq<char>, p: int) -> (k: int)
    requires
        is_char_boundary(encode_utf8(t), p),
    ensures
        0 <= k <= t.len(),
        off(t, k) == p,
    decreases t.len(),
{
    encode_utf8_valid_utf8(t);
    if p == 0 {
        assert(t.take(0) =~= Seq::<char>::empty());
        0
    } else {
        if t.len() == 0 {
            assert(false);
        }
        lemma_first(t);
        let w = encode_scalar(t[0] as u32).len() as int;
        let j = lemma_boundary_offset(t.drop_first(), p - w);
        lemma_off_cons(t, j + 1);
        j + 1
    }
}

/// Offsets grow with the index.
pub(crate) proof fn lemma_off_mono(t: Seq<char>, i: int, j: int)
    requires
        0 <= i <= j <= t.len(),
    ensures
        off(t, i) <= off(t, j),
        i < j ==> off(t, i) < off(t, j),
{
    if i < j {
        lemma_encode_utf8_len_strictly_monotonic(t, i, j);
        assert(t.take(i) =~= t.subrange(0, i));
        assert(t.take(j) =~= t.subrange(0, j));
    }
}

/// Offsets are one to one.
pub(crate) proof fn lemma_off_inj(t: Seq<char>, i: int, j: int)
    requires
        0 <= i <= t.len(),
        0 <= j <= t.len(),
        off(t, i) == off(t, j),
    ensures
        i == j,
{
    if i < j {
        lemma_off_mono(t, i, j);
    } else if j < i {
        lemma_off_mono(t, j, i);
    }
}

/// The first boundary after a character's offset is the next one's.
pub(crate) proof fn lemma_next_boundary(t: Seq<char>, k: int, q: int)
    requires
        0 <= k < t.len(),
        off(t, k) < q,
        is_char_boundary(encode_utf8(t), q),
    ensures
        off(t, k + 1) <= q,
{
    let j = lemma_boundary_offset(t, q);
    if j <= k {
        lemma_off_mono(t, j, k);
    } else {
        lemma_off_mono(t, k + 1, j);
    }
}

/// A one-byte encoding is the character's code; a longer one starts with a
/// byte from 0xC0 and ends with one from 0x80.
pub(crate) proof fn lemma_scalar(c: char)
    ensures
        ({
            let e = encode_scalar(c as u32);
            &&& 1 <= e.len() <= 4
            &&& e.len() == 1 <==> (c as u32) < 0x80
            &&& e.len() == 1 ==> e[0] as u32 == c as u32
            &&& e.len() > 1 ==> e[0] >= 0xc0 && e[e.len() - 1] >= 0x80
        }),
{
    let v = c as u32;
    char_is_scalar(c);
    assert(v <= 0x7f ==> ((v & 0x7f) as u8) as u32 == v) by (bit_vector);
    assert((0x80 | (v & 0x3f) as u8) >= 0x80) by (bit_vector);
    assert((0xC0 | ((v >> 6) & 0x1F) as u8) >= 0xc0) by (bit_vector);
    assert((0xE0 | ((v >> 12) & 0x0F) as u8) >= 0xc0) by (bit_vector);
    assert((0xF0 | ((v >> 18) & 0x7) as u8) >= 0xc0) by (bit_vector);
}

/// The byte at a character's offset.
pub(crate) proof fn lemma_byte_at(t: Seq<char>, k: int)
    requires
        0 <= k < t.len(),
    ensures
        ({
            let b = encode_utf8(t)[off(t, k)];
            &&& b < 0x80 <==> (t[k] as u32) < 0x80
            &&& b < 0x80 ==> b as u32 == t[k] as u32 && off(t, k + 1) == off(t, k) + 1
        }),
{
    lemma_split(t, k);
    lemma_first(t.skip(k));
    lemma_scalar(t[k]);
    assert(t.skip(k)[0] == t[k]);
    let e = encode_scalar(t[k] as u32);
    assert(encode_utf8(t)[off(t, k)] == e[0]);
    assert(t.take(k + 1) =~= t.take(k).push(t[k]));
    encode_utf8_push(t.take(k), t[k]);
}

/// The byte before a character's offset.
pub(crate) proof fn lemma_byte_before(t: Seq<char>, k: int)
    requires
        0 < k <= t.len(),
    ensures
        ({
            let b = encode_utf8(t)[off(t, k) - 1];
            &&& b < 0x80 <==> (t[k - 1] as u32) < 0x80
            &&& b < 0x80 ==> b as u32 == t[k - 1] as u32 && off(t, k - 1) == off(t, k) - 1
        }),
{
    lemma_split(t, k);
    assert(t.take(k) =~= t.take(k - 1).push(t[k - 1]));
    encode_utf8_push(t.take(k - 1), t[k - 1]);
    lemma_scalar(t[k - 1]);
    let e = encode_scalar(t[k - 1] as u32);
    assert(encode_utf8(t)[off(t, k) - 1] == e[e.len() - 1]);
}

/// Bytes `p..p + n.len()` of `b` are `n`.
pub(crate) open spec fn bytes_at(b: Seq<u8>, n: Seq<u8>, p: int) -> bool {
    0 <= p && p + n.len() <= b.len() && b.subrange(p, p + n.len()) == n
}

/// Characters `k..k + n.len()` of `t` are `n`.
pub(crate) open spec fn chars_at(t: Seq<char>, n: Seq<char>, k: int) -> bool {
    0 <= k && k + n.len() <= t.len() && t.subrange(k, k + n.len()) == n
}

/// A text's encoding that starts with a text's encoding starts with that
/// text.
pub(crate) proof fn lemma_prefix(n: Seq<char>, s: Seq<char>)
    requires
        bytes_at(encode_utf8(s), encode_utf8(n), 0),
    ensures
        chars_at(s, n, 0),
    decreases n.len(),
{
    let en = encode_utf8(n);
    let es = encode_utf8(s);
    if n.len() == 0 {
        assert(s.subrange(0, 0) =~= n);
    } else {
        lemma_first(n);
        assert(es.len() > 0);
        if s.len() == 0 {
            assert(false);
        }
        lemma_first(s);
        assert(es[0] == en[0]) by {
            assert(es.subrange(0, en.len() as int)[0] == en[0]);
        }
        let w = length_of_first_scalar(en);
        assert(length_of_first_scalar(es) == w);
        assert forall|i: int| 0 <= i < w implies es[i] == en[i] by {
            assert(es.subrange(0, en.len() as int)[i] == en[i]);
        }
        assert(decode_first_scalar(es) == decode_first_scalar(en));
        encode_utf8_first_scalar(n);
        encode_utf8_first_scalar(s);
        char_u32_cast(n[0], decode_first_scalar(en));
        char_u32_cast(s[0], decode_first_scalar(es));
        assert(n[0] == s[0]);
        let n1 = n.drop_first();
        let s1 = s.drop_first();
        assert(encode_utf8(s1).subrange(0, encode_utf8(n1).len() as int) =~= encode_utf8(n1)) by {
            assert forall|i: int| 0 <= i < encode_utf8(n1).len() implies encode_utf8(s1)[i]
                == encode_utf8(n1)[i] by {
                assert(es.subrange(0, en.len() as int)[w + i] == en[w + i]);
            }
        }
        lemma_prefix(n1, s1);
        assert(s.subrange(0, n.len() as int) =~= seq![s[0]] + s1.subrange(0, n1.len() as int));
        assert(n =~= seq![n[0]] + n1);
    }
}

/// At a character's offset, the bytes of `n` stand there exactly when its
/// characters do.
pub(crate) proof fn lemma_match(t: Seq<char>, n: Seq<char>, k: int)
    requires
        0 <= k <= t.len(),
    ensures
        bytes_at(encode_utf8(t), encode_utf8(n), off(t, k)) <==> chars_at(t, n, k),
{
    lemma_split(t, k);
    let b = encode_utf8(t);
    let p = off(t, k);
    let s = t.skip(k);
    if chars_at(t, n, k) {
        assert(s =~= n + s.skip(n.len() as int));
        encode_utf8_concat(n, s.skip(n.len() as int));
        assert(b.subrange(p, p + encode_utf8(n).len()) =~= encode_utf8(n));
    }
    if bytes_at(b, encode_utf8(n), p) {
        assert(encode_utf8(s).subrange(0, encode_utf8(n).len() as int) =~= encode_utf8(n));
        lemma_prefix(n, s);
        assert(t.subrange(k, k + n.len()) =~= s.subrange(0, n.len() as int));
    }
}

/// A nonempty text's encoding only stands at a boundary.
pub(crate) proof fn lemma_match_boundary(t: Seq<char>, n: Seq<char>, p: int)
    requires
        n.len() > 0,
        bytes_at(encode_utf8(t), encode_utf8(n), p),
    ensures
        is_char_boundary(encode_utf8(t), p),
{
    lemma_first(n);
    let b = encode_utf8(t);
    let en = encode_utf8(n);
    encode_utf8_valid_utf8(t);
    assert(b[p] == en[0]) by {
        assert(b.subrange(p, p + en.len())[0] == en[0]);
    }
    is_char_boundary_iff_not_is_continuation_byte(b, p);
}

/// The encoding of the whole text is its last offset.
pub(crate) proof fn lemma_off_end(t: Seq<char>)
    ensures
        off(t, t.len() as int) == encode_utf8(t).len(),
{
    assert(t.take(t.len() as int) =~= t);
}

/// A text with a blank after it is one byte longer.
pub(crate) proof fn lemma_push_space(t: Seq<char>)
    ensures
        encode_utf8(t.push(' ')) == encode_utf8(t) + seq![32u8],
{
    encode_utf8_push(t, ' ');
    lemma_scalar(' ');
    assert(encode_scalar(' ' as u32) =~= seq![32u8]);
}

} // verus!
